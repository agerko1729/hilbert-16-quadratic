import AscendDuneGladeRigid261
import AscendDuneRillLow261
import AscendDuneRillHigh261
import AscendDuneRillGuard261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Dune.Stream (lo D₁ E₁)
local notation "Φ"=>Stream.P
open Stream.Rill (total)
variable {P:Positive.Profile}

theorem pressure (h:Rail p P) (hy:0<y):Φ p y<total p:=by
  let c:=Fence.Port.go p 1
  obtain ⟨m,k⟩:=h.stage (right_mem_Icc.mpr zero_le_one)
  have hz:c.α=0:=(h.toCold.straight h.sink).joined
  have hv:c.β=total p:=by
    dsimp only [c,Fence.Port.go];rw [Drive.shifted_β,Fence.Port.eval_lift,one_mul]
    unfold total Params.α;ring
  have ht:=Stream.Rill.pole_P k.toGood hz hy
  rw [hv] at ht
  have hr:Φ c y=Φ p y:=by rw [show c=Fence.Two.rise p (p.j-1*p.R p.A) from Fence.Port.goes ..];rfl
  exact hr.symm.trans_lt ht
def Screen (p:Params):=∀y,0<y→Φ p y≤total p
theorem stop (h:Sun p) (ht:p.θ<0) (ha:lo p<0):Rock.K p p.A<0:=by
  have hp:=h.pos
  have hk:=h.k_pos
  have hv:p.q*p.A-p.k<0:=by unfold lo at ha;linarith only [ha,hp]
  have he:p.k*p.A^2*(Rock.K p p.A-p.θ)= -p.t^2*lo p*(p.q*p.A-p.k):=by
    rw [Stream.expand' hp.ne']
    have hq:=h.left
    unfold Params.θ lo D₁ E₁ Params.t
    field_simp;unfold Params.k;ring
  have hu:Rock.K p p.A-p.θ≤0:=nonpos_of_mul_nonpos_right (he.trans_le
    (by linarith only [mul_nonneg (sq_nonneg p.t) (mul_pos_of_neg_of_neg ha hv).le])) (by positivity)
  exact (sub_nonpos.mp hu).trans_lt ht
theorem descent (h:Sun p) (ht:p.θ<0) (ha:lo p<0) (hy:p.A≤y):Rock.K p y<0:=by
  have hb:=h.pos
  have hd:=h.pos.trans_le hy
  have he:=Stream.E_pos h
  have hK(z) (hz:0<z):z^2*Rock.K p z=p.C*z^2+(E₁ p-D₁ p)+2*E₁ p/z:=by rw [Stream.expand' hz.ne'];field_simp
  apply neg_of_mul_neg_right (a:=y^2) _ (sq_nonneg _)
  have hw:=mul_neg_of_pos_of_neg (sq_pos_of_pos hb) (stop h ht ha)
  rw [hK _ hb] at hw
  rw [hK _ hd]
  linarith only [hw,mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hb.le hy 2) h.down.le,
    div_le_div_of_nonneg_left (show 0≤2*E₁ p by positivity) hb hy]
theorem Screen.high (w:Screen p) (h:Sun p) (ht:p.θ<0) (hv:0<total p) (hy:p.A≤y):Φ p y<total p:=by
  have hp:=h.pos.trans_le hy
  rcases le_or_gt 0 (lo p) with ha|ha
  ·exact (mul_neg_of_pos_of_neg (add_pos zero_lt_one hp) ((Stream.front h ha hp).trans_lt ht)).trans hv
  apply (w y hp).lt_of_ne
  intro he
  have hm:IsLocalMax (Stream.P p) y:=by
    filter_upwards [Ioi_mem_nhds hp] with z hz
    exact (w z hz).trans_eq he.symm
  exact (descent h ht ha hy).ne ((Stream.Rill.PD _ hp.ne').deriv.symm.trans hm.deriv_eq_zero)
theorem Screen.clear (w:Screen p) (h:Sun p) (ht:p.θ<0) (hb:0<p.β) (ha:0≤p.α) (hy:p.A<y):p.R y<0:=by
  rw [Stream.force h (h.pos.trans hy).ne']
  have he:=w.high h ht (show 0<total p from add_pos_of_nonneg_of_pos ha hb) hy.le
  unfold total at he
  linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hy) (sub_neg.mpr he),mul_nonneg ha (add_pos zero_lt_one h.pos).le]
theorem Screen.vertex (w:Screen p) (h:Sun p) (ht:p.θ<0) (hb:0<p.β) (ha:p.α=0):Confinement.slope p p.A<0:=by
  rw [Stream.rise h h.pos.ne',ha,sub_self,zero_mul,add_zero,sub_zero]
  have hT:total p=p.β:=by rw [total,ha,zero_add]
  exact sub_neg.mpr ((w.high h ht (hT.trans_gt hb) le_rfl).trans_eq hT)

end Glade

end Chambers.Ascend.Dune
