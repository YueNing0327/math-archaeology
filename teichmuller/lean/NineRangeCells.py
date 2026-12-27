"""Print candidate rows only. NineRange.cover_checked verifies all of them in Lean."""
scale = 100_000_000

def propose(left):
    # y / scale is a rational upper bound for h_(141/22)(left/scale).
    c = 119 * (scale - left) * scale
    rhs = (scale - left)**141 * c**22
    low, high = -1, 6 * scale
    while low + 1 < high:
        y = (low + high) // 2
        if max(c - 141 * left * y, 0)**22 * scale**141 <= rhs:
            high = y
        else:
            low = y
    right = min(scale, 2 * scale * (7 * scale)**7 // (7 * scale + high)**7)
    if right <= left:
        raise RuntimeError("Insufficient precision")
    return right, high

def cells():
    left = scale // 64
    while left < scale:
        right, y = propose(left)
        yield f"({right},{y})"
        left = right

if __name__ == "__main__":
    rows = list(cells())
    print(",\n".join("  " + ", ".join(rows[i:i+4]) for i in range(0, len(rows), 4)))
