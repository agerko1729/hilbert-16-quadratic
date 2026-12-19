import InletFoam261
import InletSide261

/-! The adjoint polynomial over the active upper saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet) (i X:ℝ)
def wk (X:ℝ):=(1+a.q)*X^2 - a.q*(a.u+a.v)*X - (1-a.q)*a.u*a.v
def nk:=i-a.q*(a.v-i)
def bk:=2*i+a.nk i
def φ:=2*i*(a.v-i)+a.nk i*(X-i)
def pk:=a.v*a.bk i+(2+a.q)*a.nk i*(X-a.v)
def mk:=a.φ i X*((1+a.q)*X+a.nk i-a.q*a.u)-(X-a.u)*a.pk i X
def ck:=2*i^2*(a.v-i)
def yk:=(X-i)*(a.v-X)*a.φ i X
def yk':=(a.v+i-2*X)*a.φ i X+(X-i)*(a.v-X)*a.nk i
def dk:=(i-a.u)/4
def weight (c z:ℝ):=z*(a.mk i X+a.pk i X*z)*(X-i)^2-a.wk i*a.φ i X*(X-i)*(X-a.u-z)+
  c*a.ck i*a.wk i*(X-a.u-z)^2
def Sea (c i:ℝ):= 0<c ∧ a.u< i ∧ i<a.v ∧ 0<a.nk i ∧ 0<a.mk i a.u ∧
    ∀X∈Icc a.u a.v,0<a.φ i X ∧ 0<a.pk i X ∧
      (a.wk i*a.φ i X<a.mk i X*(i-X) ∨ 2*a.dk i<X-a.u) ∧
      a.bk i*(X-i)^2+a.φ i X*(X-i)<c*a.ck i*a.dk i ∧
      a.wk i*(a.φ i X)^2 < 4*(c*a.ck i)*a.dk i*(a.mk i X+a.pk i X*a.dk i)
theorem ak:a.σ t=a.wk 1+t:=by unfold σ B wk;ring
theorem af:a.wk X-a.wk i=(X-i)*((1+a.q)*X+a.nk i-a.q*a.u):=by unfold wk nk;ring
theorem aq:a.ck i*(a.v-X)-X*a.yk' i X+(1-a.q)*a.yk i X=(X-i)^2*a.pk i X:=by unfold ck yk' yk φ pk bk nk;ring
theorem corner:a.mk i a.v= -a.bk i*a.wk i:=by unfold mk φ pk bk nk wk;ring
theorem ridgek:(a.v-a.u)*a.mk i X=(a.v-X)*a.mk i a.u+(X-a.u)*a.mk i a.v+
    (a.v-a.u)*a.nk i*(a.v-X)*(X-a.u):=by unfold mk φ pk;ring
theorem valley (hx:X∈Icc a.u a.v) (hv:a.u<a.v) (hm:0<a.mk i a.u)
    (hn:0<a.nk i) (hb:0≤a.bk i*a.wk i):
    -a.bk i*a.wk i≤a.mk i X ∧ (X<a.v → -a.bk i*a.wk i<a.mk i X):=by
  have he:=a.ridgek i X
  rw [a.corner] at he
  have hu:=sub_pos.mpr hv
  have hk:=mul_nonneg (mul_nonneg (mul_pos hu hn).le (sub_nonneg.mpr hx.2)) (sub_nonneg.mpr hx.1)
  have hh:=add_pos_of_pos_of_nonneg hm hb
  constructor
  · apply (mul_le_mul_iff_right₀ hu).mp
    linarith only [he,hk,mul_nonneg (sub_nonneg.mpr hx.2) hh.le]
  intro ht
  apply (mul_lt_mul_iff_right₀ hu).mp
  linarith only [he,hk,mul_pos (sub_pos.mpr ht) hh]
variable {a i X} {z c:ℝ}
theorem Sea.bound (h:a.Sea c i) (hu:0<a.u) (hz:0<z) (hx:X∈Ioo a.u a.v) (hs:0<a.wk i):
    0≤a.weight i X c z ∧ (X≠i → 0<a.weight i X c z):=by
  obtain ⟨hc,hi,hv,hn,hm,ht⟩:=h
  have hb:0<a.bk i:=add_pos (mul_pos two_pos (hu.trans hi)) hn
  have hd:0<a.dk i:=div_pos (sub_pos.mpr hi) (by norm_num)
  have he:0<c*a.ck i:=mul_pos hc (mul_pos (mul_pos two_pos (sq_pos_of_pos (hu.trans hi))) (sub_pos.mpr hv))
  obtain ⟨hf,hp,hh,hk,hr⟩:=ht X ⟨hx.1.le,hx.2.le⟩
  by_cases hl:2*a.dk i<X-a.u
  · rcases lt_or_ge z (a.dk i) with hg|hg
    · have hv:0<a.weight i X c z:=Surf.thin_side hz hp he hs hb
        (a.valley i X ⟨hx.1.le,hx.2.le⟩ (hi.trans hv) hm hn (mul_pos hb hs).le).1 hk hl.le hg
      exact ⟨hv.le,fun _=>hv⟩
    obtain ⟨hw,hw'⟩:=Surf.thick_side (L:=X-a.u) (h:=X-i) hg hp he hs hd hr
    exact ⟨hw,fun hn=>hw' (sub_ne_zero.mpr hn)⟩
  have hd:X-i<0:=by unfold dk at hl;linarith only [hl,hi]
  have hv:0<a.weight i X c z:=Surf.close_side hz hp he hs hf (sub_pos.mpr hx.1) hd (by rw [neg_sub];exact hh.resolve_right hl)
  exact ⟨hv.le,fun _=>hv⟩
end Sheet
end Chambers.Sct.Inlet
