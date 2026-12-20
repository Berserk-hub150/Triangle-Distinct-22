import Std

/- Two witnesses. The vertices are 0,...,21. Bit j of row i encodes adjacency.
   All checks use kernel reduction, without native_decide. -/
namespace TD22
set_option maxHeartbeats 0
set_option maxRecDepth 20000
abbrev Graph := List Nat
def vertices := List.range 22
def adj (g : Graph) (i j : Nat) : Bool := (g[i]?.getD 0).testBit j
def nbr (g : Graph) (i : Nat) := vertices.filter (adj g i)
def simple (g : Graph) : Bool :=
  vertices.all fun i => !(adj g i i) && vertices.all fun j => adj g i j == adj g j i
def regular (g : Graph) : Bool :=
  vertices.all fun i => (nbr g i).length == 9
-- Every edge between neighbors j < k of i forms one triangle through i.
def incident (g : Graph) (i : Nat) : Nat :=
  let ns := nbr g i
  (ns.map fun j => (ns.filter fun k => j < k && adj g j k).length).sum
def edges (g : Graph) : Nat :=
  (vertices.map fun i => ((nbr g i).filter fun j => i < j).length).sum
def triangles (g : Graph) : Nat :=
  (vertices.map fun i =>
    let ns := nbr g i
    (ns.map fun j => (ns.filter fun k => i < j && j < k && adj g j k).length).sum).sum
def certificate (g : Graph) : Prop :=
  simple g = true ∧ regular g = true ∧
  vertices.map (incident g) = vertices.map (fun i => i + 3) ∧
  edges g = 99 ∧ triangles g = 99

def A : Graph := [182678, 276073, 2175593, 1214870, 1062505, 1444246, 2722070, 2953769, 1246825, 1190294, 1730834, 1189481, 2932886, 1199638, 2995201, 2969673, 2933188, 1060649, 2740386, 2479296, 143160, 905412]
def B : Graph := [299946, 1125461, 430890, 2124885, 1839786, 2690133, 2655146, 1296465, 2649157, 2640981, 2769706, 2638762, 1531925, 1544458, 2629512, 1515717, 1487010, 1422468, 1290261, 2117488, 503954, 544616]
theorem witnessA : certificate A := by unfold certificate; decide +kernel
theorem witnessB : certificate B := by unfold certificate; decide +kernel
theorem distinctEdge : adj A 0 2 ≠ adj B 0 2 := by decide +kernel
theorem existence : ∃ g : Graph, certificate g := ⟨A, witnessA⟩
#print axioms witnessA
#print axioms witnessB
#print axioms distinctEdge
#print axioms existence
def triangleDistinct (g : Graph) : Prop := (vertices.map (incident g)).Nodup
def admissible (g : Graph) : Prop :=
  simple g = true ∧ regular g = true ∧ triangleDistinct g

theorem distinctCounts (g : Graph) (h : certificate g) : triangleDistinct g := by
  unfold triangleDistinct
  rw [h.2.2.1]
  decide +kernel

theorem admissibleA : admissible A :=
  ⟨witnessA.1, witnessA.2.1, distinctCounts A witnessA⟩
theorem admissibleB : admissible B :=
  ⟨witnessB.1, witnessB.2.1, distinctCounts B witnessB⟩

theorem order22 : ∃ g : Graph, admissible g := ⟨A, admissibleA⟩

theorem strictInequalityFalse :
    ¬ (∀ g : Graph, admissible g → edges g < triangles g) := by
  intro h
  have wrong := h A admissibleA
  rw [witnessA.2.2.2.1, witnessA.2.2.2.2] at wrong
  exact Nat.lt_irrefl _ wrong

#print axioms admissibleA
#print axioms admissibleB
#print axioms order22
#print axioms strictInequalityFalse
end TD22
