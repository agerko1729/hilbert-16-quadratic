import SkiesHavenBasis261
import AscendDunePhase261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

def cap (p:Params) (y:ℝ):=p.k*p.A*((1+p.q)*y-p.q)-(1+p.q)*y*(p.k+p.q*y)
theorem shadow (h:Rest p) (hx:x≠0):
    p.k*well p x=(p.A+x)*(p.k*(p.β-(1-x)*p.θ)*x^2-(1-x)*p.t^2*cap p x):=by
  have ht:=h.bank.ne'
  have hk:=h.k_pos.ne'
  unfold well FourCycles.Confinement.c₁ FourCycles.Confinement.c₂
  rw [←h.ceiling,Ascend.ceiling,p.interpolate_e h.pos ht,h.pole]
  unfold cap Params.θ Params.t
  generalize hb:1+2*p.q=t at ht ⊢
  field_simp
  rw [←hb];unfold Params.k;ring
theorem shadow_pos (h:Rest p) (ht:0<p.θ) (hb:p.θ≤p.β) (hx:x∈Ioo (0:ℝ) 1) (hu:well p x≤0):
    0<X p:=by
  have ha:=h.pos
  have hk:=h.k_pos
  have hq:=h.left
  have he:0<cap p x:=by
    have hg:=mul_nonpos_of_nonneg_of_nonpos hk.le hu
    rw [shadow h hx.1.ne'] at hg
    have hf:=nonpos_of_mul_nonpos_right hg (add_pos ha hx.1)
    have hh:0<p.β-(1-x)*p.θ:=by linarith only [hb,mul_pos hx.1 ht]
    apply pos_of_mul_pos_right _ (mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg p.t))
    linarith only [mul_pos (mul_pos hk hh) (sq_pos_of_pos hx.1),hf]
  have hl:0<(1+p.q)*x-p.q:=by
    unfold cap at he
    apply pos_of_mul_pos_right _ (mul_pos hk ha).le
    linarith only [he,mul_pos (mul_pos (add_pos zero_lt_one hq) hx.1) (add_pos hk (mul_pos hq hx.1))]
  apply pos_of_mul_pos_left _ hl.le
  unfold X cap Params.k at *
  linarith only [he,mul_nonneg (mul_pos hq (add_pos zero_lt_one hq)).le (sq_nonneg (1-x))]
theorem width (h:Rest p) (ht:0<p.θ) (hb:p.θ≤p.β) (ho:side p false):0<X p:=by
  have hq:Quay p:=⟨h.pos,h.left,h.right,h.down,h.pole,h.away,ho⟩
  obtain ⟨x,hx,he⟩:=hq.between
  apply shadow_pos h ht hb (x:= -x) ⟨neg_pos.mpr hx.2,by linarith only [hx.1]⟩
  rw [show well p (-x)=Fence.Two.quartic p x by unfold well Fence.Two.quartic FourCycles.Confinement.c₁ FourCycles.Confinement.c₂;ring]
  exact he.le
theorem lean_angle (h:Rest p) (ht:0<p.θ) (hu:0<X p) (hg:grade p≤0):p.q<1/3:=by
  rw [h.grade,score] at hg
  have hs:p.q*p.A-p.k<0:=neg_of_mul_neg_left
    (by linarith only [hg,mul_pos (mul_pos h.k_pos (sq_pos_of_pos (add_pos zero_lt_one h.pos))) ht]) h.away.le
  have he:=mul_pos hu h.left
  have hv:=mul_neg_of_neg_of_pos hs h.k_pos
  unfold X Params.k at he hv
  linarith only [he,hv]
end Chambers.Skies.Median.Haven.Birch