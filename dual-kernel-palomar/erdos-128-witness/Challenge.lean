import Std

namespace Erdos128Witness

def edgeCost (h : List Rat) (edges : List (Nat × Nat)) : Rat :=
  (edges.map fun e => h[e.1]! * h[e.2]!).sum

def pentagon : List (Nat × Nat) :=
  [(0,1), (1,2), (2,3), (3,4), (4,0)]

def pentagonHalf : List Rat := [1/5, 0, 1/5, 0, 1/10]

def a3 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),
   (3,6),(3,7),(4,7)]

def a3Half : List Rat := [0, 1/5, 0, 1/5, 1/10, 0, 0, 0]

def completionEnvelopeBelowBend (s : Rat) : Rat :=
  s * (1/2 - s) / 2 + 2 * (3/8 - s) * (3/8 - s)

theorem pentagon_witness :
    pentagonHalf.sum = 1/2 ∧ edgeCost pentagonHalf pentagon = 1/50 := by sorry

theorem a3_face_witness :
    a3Half.sum = 1/2 ∧ edgeCost a3Half a3 = 1/50 := by sorry

theorem two_pentagon_mixture (a b : Rat) (mass : a + b = 1) :
    a*a + 2*a*b + b*b = 1 := by sorry

theorem universal_487_20000_comparison :
    (1/50 : Rat) < 76/3125 ∧ (76/3125 : Rat) < 487/20000 ∧
    (487/20000 : Rat) < 61/2500 ∧ (61/2500 : Rat) < 489/20000 ∧
    (489/20000 : Rat) < 2449/100000 ∧ (2449/100000 : Rat) < 27/1024 := by sorry

theorem universal_487_20000_margins :
    (487/20000 : Rat) - 1/50 = 87/20000 ∧ (61/2500 : Rat) - 487/20000 = 1/20000 ∧
    (489/20000 : Rat) - 487/20000 = 1/10000 ∧ (2449/100000 : Rat) - 487/20000 = 7/50000 := by sorry

theorem universal_487_20000_thresholds :
    completionEnvelopeBelowBend (1473/4000) = 779187/32000000 ∧
    completionEnvelopeBelowBend (1473/4000) < 487/20000 ∧
    (487/20000 : Rat) - completionEnvelopeBelowBend (1473/4000) = 13/32000000 ∧
    4 * (487/20000 : Rat) * (2/3) * (2/3) = 487/11250 ∧
    (487/11250 : Rat) > 2/47 ∧ 2 * (3197/20000 : Rat) > 8 * (487/20000) := by sorry

end Erdos128Witness
