import SignKey261
import PairColor261
import LayerSum261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Pairs
open Chambers.Affine Chambers.Signs
abbrev Bits := Bool × Bool × Bool × Bool
abbrev Label := Profile × Bits
variable {s : ℝ} {p : Params} {q : Profile} {k : ℕ} {w : Bits} {l : Code}

def label (x : sourceFields s equalCounts) : Label := (Chambers.profile x,flags (key x))

theorem invariant {x y : sourceFields s equalCounts} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    label x = label y :=
  Prod.ext (congrArg (fun a : Profile × ℕ∞ × ℕ∞ => a.1) (Hopf.row_eq h)) (congrArg flags (Signs.invariant h))

def sees (s : ℝ) (k : ℕ) (v : Label) :=
    ∃ x : sourceFields s equalCounts, label x = v ∧ sizes x 0 = (↑k,↑k)

theorem observe (h : Birth p q k) (ht : full (F p,0) l) (hn : 1 < (k : ℕ∞))
    (hs : (if q.1 = 1 then 1 else -1) = s) (hw : flags l = w) :
    sees s k (q,w) := by
  obtain ⟨x,hx,he⟩ := access hn ht.1 (h.center hs)
  refine ⟨x,Prod.ext (congrArg (fun a : Profile × ℕ∞ × ℕ∞ => a.1) hx) ?_,congrArg Prod.snd hx⟩
  exact (congrArg flags (he.trans ht.2)).trans hw

theorem lower (n : ℕ) (labels : Fin n → Label) (h : Function.Injective labels)
    (hw : ∀ i, sees s k (labels i)) : (n:Cardinal) ≤ bins s equalCounts (↑k,↑k) :=
  layer_lower label (fun _ _ he => invariant he) n labels h hw

end Chambers.Pairs
