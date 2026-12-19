import KeelEnd261
import CorkCounts261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

def Visit (f:Coeff) (v:Site):=Place v ∧ JoinedIn U f (F v)
def See (f:Coeff) (v:Site):=∃ᶠ z in 𝓝 v,Visit f z
structure Water (v:Site):Prop where
  high:High (decode v)
  excess:Excess v
  weak:(decode v).α=0
structure Shore (v:Site):Prop extends Water v where
  wet:Wet v
theorem Water.peak (h:Water v):∃w,Peak v w:=Shoal.peak h.high h.excess
theorem Water.back (h:Water v):0<(decode v).β:=(mul_pos (add_pos one_pos h.high.mode.1) h.high.bound.1.2.2.2).trans h.excess
theorem at_exit (h:Keel.Exit f):∃v,Shore v ∧ See f v ∧ Fade.score (decode v)≠0:=by
  obtain ⟨v,h,he,hh⟩:=h
  exact ⟨v,⟨⟨h.well,h.excess,he⟩,h.wet⟩,
    h.arrive.settle.mono (fun _ he=>⟨he.2.1.place,he.2.2⟩),hh⟩
namespace Form
def P (p:Params):=1+2*p.q
def B (p:Params):=P p*p.A
def C (p:Params):=(B p)^2*p.C
def d (p:Params):= -1+B p-2*C p-p.e*B p*P p
def H (p:Params) (x:ℝ):=p.q*x^3+(B p-1-p.q)*x^2+(1+d p-B p+C p)*x-C p
theorem high (h:p.indefinite):0<P p:=by have :=h.2.2.1;unfold P;positivity
theorem base (h:p.indefinite):0<B p:=mul_pos (high h) h.1
theorem top (h:p.indefinite):0<C p:=mul_pos (sq_pos_of_pos (base h)) h.2.1
theorem root (h:p.indefinite) (hz:p.α=0):p.R p.A=0:=by
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (add_pos one_pos h.1).ne')
theorem j (h:p.indefinite) (hz:p.α=0):p.j=(2+p.q+d p-B p+C p)/(P p)^2:=by
  have hh:=root h hz
  have hq:=h.2.2.1
  rw [p.R_at_A h.1.ne' (by positivity)] at hh
  unfold d C B P Params.t at *
  field_simp at hh ⊢
  linear_combination hh
theorem signs (h:High p) (hz:p.α=0):0<d p ∧ 0<1+d p-B p+C p:=by
  have hq:=h.mode.2.2.1
  have hk:0<p.k:=sub_pos.mpr h.mode.2.2.2
  have hc:p.C<p.θ:=by unfold Params.θ;apply lt_add_of_pos_right;positivity
  have he:=p.interpolate_e h.mode.1 (high h.mode).ne'
  have ha:=h.bound.2.1
  have ht:0<p.t:=by unfold Params.t;positivity
  have hp:2*p.A*p.C+p.e<0:=by
    linarith only [hz,he,h.bound.2.2.2,mul_lt_mul_of_pos_left hc (add_pos one_pos h.mode.1),
      mul_pos (sub_pos.mpr ha) (mul_pos (add_pos one_pos hq) (sq_pos_of_pos ht))]
  have hb:1<B p:=by unfold B P;linarith only [ha,mul_pos hq h.mode.1]
  have hh:d p>B p-1:=by
    unfold d C B
    linarith only [mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos (high h.mode)) h.mode.1) hp]
  constructor <;> linarith only [hb,hh,top h.mode]
theorem identity (h:p.indefinite) (hz:p.α=0) (hx:x≠0):
    x^2*(P p)^2*p.R (p.A/x)=(x-1)*H p x:=by
  have ha:=h.1
  have hq:=h.2.2.1
  unfold Params.R Params.xNull
  rw [j h hz]
  unfold H d C B P
  field_simp;ring
end Form
end Chambers.Sct.Jump.Shoal.Wake
