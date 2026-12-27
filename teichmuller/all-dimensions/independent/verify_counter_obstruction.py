"""Rational comparisons for counter-obstruction.md. No numerical quadrature."""
from fractions import Fraction as Q


def main():
    if not __debug__:
        raise RuntimeError('Run without -O.')
    M=10**8
    assert 2**9411 < Q(1499,2)**1000 and 1500**894 < 750**1000
    assert 2/Q('10.5')/750>Q(1,4000)
    assert Q('9.411') < Q('10.5')-1
    assert Q('8.411')/Q('9.411') < Q('.894')
    assert Q('.894')*751/(7*2**7)<1
    assert (2+Q(1,512))*Q('.9')**9 < 1
    assert Q('.9')/(1+Q(4000,8960))>Q('.62')
    assert Q(1+2000*M*M,M**9) < Q('.001')
    assert (4*Q(9,8)*4000*Q(27,8)/Q('.04'))**9 < M**7
    assert Q(121,131)>Q('1.03')*Q('.894')
    assert Q('.03')*(Q(M,2)-Q(3,M))>Q(1,2)
    A,B=(Q('1.001'),Q('.36'),0,Q('.118')),(Q('1.001'),Q('.118'))*2
    total=max(v[i]+v[i-1] for i in range(4) for v in (A,B))
    assert total==Q('1.361') and total+Q('.04')<Q('.999')+Q('.62')
    print('PASS: obstacle and recovery constants, 9 <= p <= 9.411.')


if __name__=='__main__':
    main()
