import CornersRows261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Corners
open Chambers.Affine
variable {f:Coeff} {m z:Plane} {G:Set Plane}
open Offset (Raw)
open Ascend (alternate_raw rawOf spec_raw score_down)
variable {n:ℕ}
variable {p:Raw}

open FourCycles (Params DoubleParams)
open Bautin (model)
open Perturb (coefficients)

theorem ChamberTag {g:Coeff} (hq:g 3<0) (hc:0<g 5) (hd:g 9=0) (he:g 10=1) (hf:g 11=0):
    leadingTag g= -2:=by
  apply Binary.negdef_iff.mpr
  intro x y hv
  simp [Binary.halfJac,hd,he,hf]
  rcases hv with hx|hy
  · linarith only [mul_neg_of_neg_of_pos hq (sq_pos_of_ne_zero hx),
      mul_nonneg hc.le (sq_nonneg y)]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hq.le (sq_nonneg x),mul_pos hc (sq_pos_of_ne_zero hy)]
theorem Room.all (h:Room f m):(field f).cycles=(field f).nest m:=by
  ext G
  exact ⟨fun hG=>⟨hG,(field_eval ..).trans h.zero,h.surround hG.1⟩,fun hG=>hG.1⟩
theorem Room.nobad (h:Room f m) (ht:tr f m≠0):¬badFinite f:=by
  rintro ⟨a,hz,he|⟨he,hf⟩⟩
  · exact h.simple _ hz he
  exact ht (h.unique hz he.le ▸ hf)
theorem scope {q:Params} (h:q.q<0) (hc:0<q.C) (hm:m∈q.field.good):
    Room (model q) m:=by
  refine ⟨ChamberTag h hc rfl rfl rfl,?_,?_⟩
  · rw [←field_eval,Ascend.model_field];exact hm.1
  rw [←field_det,Ascend.model_field];exact FourCycles.good_det hm
end Chambers.Corners