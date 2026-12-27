"""Print candidate rows only. OctRange.cover_checked verifies all of them in Lean."""
scale = 100_000_000

def propose(left):
    # y / scale is a rational upper bound for h_(837/125)(left/scale).
    c = 712 * (scale - left) * scale
    rhs = (scale - left)**837 * c**125
    low, high = -1, 6 * scale
    while low + 1 < high:
        y = (low + high) // 2
        if max(c - 837 * left * y, 0)**125 * scale**837 <= rhs:
            high = y
        else:
            low = y
    right = min(scale, 2 * scale * (6 * scale)**6 // (6 * scale + high)**6)
    if right <= left:
        raise RuntimeError("Insufficient precision")
    return right, high

def cells():
    left = scale // 32
    while left < scale:
        right, y = propose(left)
        yield f"({right},{y})"
        left = right

if __name__ == "__main__":
    rows = list(cells())
    print(",\n".join("  " + ", ".join(rows[i:i+4]) for i in range(0, len(rows), 4)))


