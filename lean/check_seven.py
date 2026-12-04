"""An independent finite check of the need to select the two deletions."""
from itertools import product

L = ((0, (1, ((2, (3, 5)), 6))), 4)
R = (((0, 1), 2), ((3, 6), (5, 4)))
D = {0, 1, 3}


def orders(tree):
    if isinstance(tree, int):
        return [(tree,)]
    a, b = tree
    return [z for x, y in product(orders(a), orders(b)) for z in (x + y, y + x)]


def pairs(order):
    return {(x, y) for i, x in enumerate(order) for y in order[i+1:]}


def main():
    left, right = [list(map(pairs, orders(tree))) for tree in (L, R)]
    assert len(left) == len(right) == 64
    assert left[0] - right[0] == {(5, 6)}
    minima = []
    for deleted in (set(), {2}, {4}, {2, 4}):
        feasible = []
        for x, y in product(left, right):
            crossings = [p for p in x-y if deleted.isdisjoint(p)]
            if all(D.isdisjoint(p) for p in crossings):
                feasible.append(len(crossings))
        minima.append(min(feasible))
    if minima != [1, 0, 0, 0]:
        raise ValueError("Unexpected protected minima")
    print("Seven-label negative control:", minima)


if __name__ == "__main__":
    main()
