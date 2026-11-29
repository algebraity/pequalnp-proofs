import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73009

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [10, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658081 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73009

theorem PEqualNP.Outside.L_meta_73009 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658081 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73009.witness, PEqualNP.Outside.L_meta_73009.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_73009.witness_represents⟩
