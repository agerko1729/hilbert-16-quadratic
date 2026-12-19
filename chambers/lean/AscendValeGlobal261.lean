import AscendValeTotal261
import AscendValeBudget261
import AscendValeAngle261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

variable {f : Coeff} {b : Bool}
theorem land_high (h : Fold f b p) (hq : 0<p.q)
    (ht : ∀ a∈box p, Total f b a) : Landing f b := by
  have hi := h.1.toMark
  let L := budget p
  have hl : 0<L := (label_pos hi).trans (budget_gt hi)
  have g := Board.box hi.toArea.toIndex hq hl
  let S := tiles f b (box p) L
  have hu : code p∈S := ⟨⟨here p,h.1,(label_le hi hl.le).mp (budget_gt hi).le⟩,h⟩
  have hc : Continuous (fun x : Patch => rise x.1) := by unfold rise;fun_prop
  obtain ⟨x,hx,hm⟩ := g.tiled.exists_isMaxOn ⟨_,subset_closure hu⟩ hc.continuousOn
  obtain ⟨⟨he,hg,hw⟩,hu⟩ := g.touch hx
  have hh : Total f b (angle (form x)) := ht _ he
  rcases hu.classify hg (hh.1 _ hg rfl) with hF|hF
  swap;exact ⟨_,hg,hF⟩
  by_cases hj : angle (form x)=goal p
  · apply hh.bottom hF
    intro v hv h'
    have ha := h'.trans hj
    have hq' : 33/100≤v.q := by change 33/100≤(angle v).1;rw [ha];exact le_max_right _ _
    have hc' : -(1/100)≤v.C := by change -(1/100)≤(angle v).2;rw [ha];exact le_max_right _ _
    exact .inr (far_simple hv.1.toMark hq' hc')
  obtain ⟨v,hv,hv',hl'⟩ := hF.room hw (budget_wall hg.toMark hi hq he)
  have he' : angle v∈box p := hv'.symm ▸ he
  obtain ⟨u,hG,hU,hI,hL,hR⟩ := improve hv.1 hv.2.2.2 hv.2.1 hv.2.2.1 hq he' (hv'.trans_ne hj) hl'
  obtain ⟨w,hW,he'',hv''⟩ := (ht _ hI).find hG hU
  have hw' : code w∈S := ⟨⟨(show angle w∈box p from he''.symm ▸ hI),hW.1,hv''.trans hL.le⟩,hW⟩
  rw [hv',←he''] at hR
  exact (hR.not_ge (hm (subset_closure hw'))).elim

theorem lands (h : Gate f b p) (hg : 0<Shelf.grade p) (ht : ∀ a,Total f b a) : Landing f b := by
  have H := ht (angle p)
  obtain ⟨u,hu,hv,_⟩ := H.find h (h.contact (H.1 _ h rfl) hg)
  rcases hu.1.ne.lt_or_gt with hq|hq
  swap;exact land_high hu hq fun a _ => ht a
  apply (ht (angle u)).bottom hu
  intro w hw he
  have hs : w.q=u.q := congrArg Prod.fst he
  have hk := hw.1.toMark
  exact .inr (hk.toArea.negative_simple (hs.trans_lt hq) hk.zero hk.toArea.pos hk.positive)

end Chambers.Ascend.Basin.Vale
