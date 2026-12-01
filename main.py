import json
import os
import sys
import urllib.request

ENV = os.environ.get("MAKEFUN_ENV_URL") or sys.exit("MAKEFUN_ENV_URL is not set")
FILES = "abcdefgh"
MATE = 100000


def _sq(r, f):
    if 0 <= r < 8 and 0 <= f < 8 and (r + f) % 2 == 0:
        return r * 4 + (f >> 1)
    return -1


STEP, LAND = [], []
for _s in range(32):
    _r, _f = _s >> 2, (_s & 3) * 2 + (_s >> 2 & 1)
    _st, _ln = [], []
    for _dr, _df in ((-1, -1), (-1, 1), (1, -1), (1, 1)):
        _st.append(_sq(_r + _dr, _f + _df))
        _ln.append(_sq(_r + 2 * _dr, _f + 2 * _df))
    STEP.append(tuple(_st))
    LAND.append(tuple(_ln))

# Men advance, hold the back rank, like the centre; kings centralise.
MANP, KINGP = [], []
for _s in range(32):
    _r, _f = _s >> 2, (_s & 3) * 2 + (_s >> 2 & 1)
    MANP.append(6 * _r + (3 if 2 <= _f <= 5 else 0) + (5 if _r == 0 else 0))
    KINGP.append(4 - (abs(2 * _f - 7) + abs(2 * _r - 7)) // 2)


def bits(board):
    o = []
    while board:
        b = board & -board
        o.append(b.bit_length() - 1)
        board ^= b
    return o


def parse(pos):
    field, side, nc = pos.split()
    bm = bk = wm = wk = 0
    for i, ch in enumerate(field):
        if ch == "b":
            bm |= 1 << i
        elif ch == "B":
            bk |= 1 << i
        elif ch == "w":
            wm |= 1 << i
        elif ch == "W":
            wk |= 1 << i
    return bm, bk, wm, wk, 0 if side == "b" else 1, int(nc)


def sqname(s):
    r, f = s >> 2, (s & 3) * 2 + (s >> 2 & 1)
    return FILES[f] + str(r + 1)


def movestr(path):
    return "".join(sqname(s) for s in path)


def jumps(bm, bk, wm, wk, side, s, king, path, caps, out):
    # DFS one piece's capture sequence; only maximal sequences are moves.
    # Men jump forward only, kings all four ways; crowning ends the move.
    dirs = (0, 1, 2, 3) if king else ((2, 3) if side == 0 else (0, 1))
    enemy = (wm | wk) if side == 0 else (bm | bk)
    occ = bm | bk | wm | wk
    moved = False
    for d in dirs:
        m = STEP[s][d]
        l = LAND[s][d]
        if m < 0 or l < 0:
            continue
        if (enemy >> m) & 1 and not (caps >> m) & 1:
            if not (occ >> l) & 1 or l == path[0]:
                if not king and ((side == 0 and (l >> 2) == 7) or
                                 (side == 1 and (l >> 2) == 0)):
                    # Crowning ends the move: this jump completes it.
                    out.append((tuple(path + [l]), caps | (1 << m)))
                    moved = True
                else:
                    jumps(bm, bk, wm, wk, side, l, king, path + [l],
                          caps | (1 << m), out)
                    moved = True
    if not moved and len(path) > 1:
        out.append((tuple(path), caps))


def gen(bm, bk, wm, wk, side):
    # Captures are compulsory: when any exist, only they are returned.
    own_m, own_k = (bm, bk) if side == 0 else (wm, wk)
    caps = []
    for s in bits(own_m):
        jumps(bm, bk, wm, wk, side, s, False, [s], 0, caps)
    for s in bits(own_k):
        jumps(bm, bk, wm, wk, side, s, True, [s], 0, caps)
    if caps:
        return caps, True
    quiets = []
    occ = bm | bk | wm | wk
    for s in bits(own_m):
        for d in ((2, 3) if side == 0 else (0, 1)):
            t = STEP[s][d]
            if t >= 0 and not (occ >> t) & 1:
                quiets.append(((s, t), 0))
    for s in bits(own_k):
        for d in range(4):
            t = STEP[s][d]
            if t >= 0 and not (occ >> t) & 1:
                quiets.append(((s, t), 0))
    return quiets, False


def apply_move(bm, bk, wm, wk, side, move):
    path, caps = move
    a, z = path[0], path[-1]
    if side == 0:
        if (bk >> a) & 1:
            bk = (bk & ~(1 << a)) | (1 << z)
        else:
            bm &= ~(1 << a)
            if (z >> 2) == 7:
                bk |= 1 << z
            else:
                bm |= 1 << z
        wm &= ~caps
        wk &= ~caps
    else:
        if (wk >> a) & 1:
            wk = (wk & ~(1 << a)) | (1 << z)
        else:
            wm &= ~(1 << a)
            if (z >> 2) == 0:
                wk |= 1 << z
            else:
                wm |= 1 << z
        bm &= ~caps
        bk &= ~caps
    return bm, bk, wm, wk


def evaluate(bm, bk, wm, wk):
    # Black's perspective: material + piece-square + ahead-in-material term.
    s = 0
    for q in bits(bm):
        s += 100 + MANP[q]
    for q in bits(bk):
        s += 175 + KINGP[q]
    for q in bits(wm):
        s -= 100 + MANP[31 - q]
    for q in bits(wk):
        s -= 175 + KINGP[31 - q]
    pieces = (bm | bk | wm | wk).bit_count()
    if s > 0:
        s += (24 - pieces) * s // 200
    elif s < 0:
        s -= (24 - pieces) * (-s) // 200
    return s


class Abort(Exception):
    pass


TT = {}
KILLER = {}
HIST = {}
NODES = 0
BUDGET = 12000


def order(moves, is_cap, tt_move, ply):
    def key(mv):
        path, caps = mv
        sc = 0
        if mv == tt_move:
            sc += 100000
        if is_cap:
            sc += caps.bit_count() * 1000
        if KILLER.get(ply) == mv:
            sc += 500
        sc += HIST.get(mv, 0)
        return -sc
    return sorted(moves, key=key)


def search(bm, bk, wm, wk, side, depth, alpha, beta, ply, nc):
    global NODES
    NODES += 1
    if NODES > BUDGET:
        raise Abort
    if nc >= 40:
        return 0
    moves, is_cap = gen(bm, bk, wm, wk, side)
    if not moves:
        return -(MATE - ply)
    key = (bm, bk, wm, wk, side, nc)
    ent = TT.get(key)
    tt_move = None
    if ent is not None and ent[0] >= depth:
        _, flag, val, tt_move = ent
        if flag == 0:
            return val
        if flag == 1 and val >= beta:
            return val
        if flag == 2 and val <= alpha:
            return val
    if depth <= 0 and not is_cap:
        v = evaluate(bm, bk, wm, wk)
        return v if side == 0 else -v
    moves = order(moves, is_cap, tt_move, ply)
    best, best_mv = -MATE, None
    a = alpha
    for i, mv in enumerate(moves):
        nb = apply_move(bm, bk, wm, wk, side, mv)
        nnc = 0 if mv[1] else nc + 1
        if i == 0:
            sc = -search(*nb, 1 - side, depth - 1, -beta, -a, ply + 1, nnc)
        else:
            sc = -search(*nb, 1 - side, depth - 1, -a - 1, -a, ply + 1, nnc)
            if a < sc < beta:
                sc = -search(*nb, 1 - side, depth - 1, -beta, -a, ply + 1, nnc)
        if sc > best:
            best, best_mv = sc, mv
        if sc > a:
            a = sc
            if a >= beta:
                if not is_cap:
                    KILLER[ply] = mv
                    HIST[mv] = HIST.get(mv, 0) + depth * depth
                break
    if best <= alpha:
        flag = 2
    elif best >= beta:
        flag = 1
    else:
        flag = 0
    TT[key] = (depth, flag, best, best_mv)
    return best


def best_move(bm, bk, wm, wk, side, nc):
    global NODES, BUDGET
    moves, is_cap = gen(bm, bk, wm, wk, side)
    if len(moves) == 1:
        return moves[0]
    pieces = (bm | bk | wm | wk).bit_count()
    BUDGET = min(18000, 13000 * 24 // max(pieces, 4))
    NODES = 0
    best_mv, best_sc = moves[0], -MATE
    depth = 1
    while depth <= 40:
        try:
            sc = search(bm, bk, wm, wk, side, depth, -MATE, MATE, 0, nc)
        except Abort:
            break
        ent = TT.get((bm, bk, wm, wk, side, nc))
        if ent is not None and ent[3] is not None:
            best_mv = ent[3]
            best_sc = sc
        if abs(best_sc) >= MATE - 100:
            break
        depth += 1
    return best_mv


def post(path, body):
    req = urllib.request.Request(
        ENV + path,
        data=json.dumps(body).encode(),
        headers={"content-type": "application/json"},
    )
    try:
        with urllib.request.urlopen(req) as res:
            return json.load(res)
    except urllib.error.HTTPError as e:
        sys.exit(f"{path}: HTTP {e.code} {e.read().decode(errors='replace')}")


def choose(position, legal):
    bm, bk, wm, wk, side, nc = parse(position)
    mv = best_move(bm, bk, wm, wk, side, nc)
    s = movestr(mv[0])
    if s in legal:
        return s
    # my move generator disagrees with the env: fall back to the env's list.
    print(f"movegen mismatch: mine {s} not in {legal}", file=sys.stderr)

    def rank(m):
        path = [m[i:i + 2] for i in range(0, len(m), 2)]
        jumps = len(path) - 1 if abs(int(path[1][1]) - int(path[0][1])) == 2 else 0
        return -jumps
    return min(legal, key=rank)


while True:
    g = post("/game", {})
    if g["status"] == "done":
        break
    while g["status"] == "your_move":
        g = post("/move", {"game": g["game"],
                           "move": choose(g["position"], g["legal_moves"])})
    print(f"game {g['game']}: {g['outcome']} by {g['reason']}", file=sys.stderr)
print(f"done: {g.get('wins')} won, {g.get('draws')} drawn, {g.get('losses')} lost",
      file=sys.stderr)
