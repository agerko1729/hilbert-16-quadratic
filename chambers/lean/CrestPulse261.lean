import CrestWorks261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}
variable {W:Plane→ℝ}
variable {b:ℝ→ℝ}
open Bautin (model)
variable {A B:ℝ→ℝ} {u y t:ℝ}

structure Pulse (p:Params) (m s:Plane) (A:ℝ→ℝ) where
  U:Plane→ℝ
  b:ℝ→ℝ
  zero:U s=0
  smooth:∀z:Plane,0<z.2 → ContDiffAt ℝ 2 U z
  bill:∀z:Plane,0<z.2 → A z.2*(p.field.eval z).2+op (model p) U z=b z.2
  endpt:b s.2=0
  fall:deriv b s.2<0
  value:∀ y,0<y → y<s.2 → 0<b y ∨ (b y=0 ∧ y=m.2)
  fine:∀ y,0<y → ContDiffAt ℝ 2 b y
namespace Pulse
variable (h:Pulse p m s A)
def cost (hAB:∀ y,0<y→A y=B y):Pulse p m s B:=
  ⟨h.U,h.b,h.zero,h.smooth,fun z hz=>by rw [←hAB _ hz];exact h.bill z hz,h.endpt,h.fall,h.value,h.fine⟩

def add (g:Pulse p m s B) (ht:0≤t) (hs:0<s.2):Pulse p m s (fun y=>A y+t*B y) where
  U z:=h.U z+t*g.U z
  b y:=h.b y+t*g.b y
  zero:=by rw [h.zero,g.zero,mul_zero,add_zero]
  smooth z hz:=(h.smooth z hz).add (contDiffAt_const.mul (g.smooth z hz))
  endpt:=by rw [h.endpt,g.endpt,mul_zero,add_zero]
  fine y hy:=(h.fine y hy).add (contDiffAt_const.mul (g.fine y hy))
  fall:=by
    have ha:=((h.fine _ hs).differentiableAt (by norm_num)).hasDerivAt
    have hb:=((g.fine _ hs).differentiableAt (by norm_num)).hasDerivAt
    rw [(ha.fun_add (hb.const_mul t)).deriv]
    exact add_neg_of_neg_of_nonpos h.fall (mul_nonpos_of_nonneg_of_nonpos ht g.fall.le)
  value y hy hu:=by
    have ha:=h.value _ hy hu
    have hb:=g.value _ hy hu
    have hn:0≤t*g.b y:=mul_nonneg ht (hb.elim le_of_lt (fun e=>e.1.ge))
    rcases ha with hh|⟨he,hr⟩
    · exact .inl (add_pos_of_pos_of_nonneg hh hn)
    rw [he,zero_add]
    exact hn.eq_or_lt.elim (fun he=>.inr ⟨he.symm,hr⟩) Or.inl
  bill z hz:=by
    rw [op_sum ((h.smooth _ hz).differentiableAt (by norm_num)) ((g.smooth _ hz).differentiableAt (by norm_num))]
    linear_combination h.bill z hz + t*g.bill z hz
theorem op_scale (hv:DifferentiableAt ℝ U x) (c:ℝ):
    op f (fun z=>c*U z) x=c*op f U x:=by
  unfold op;rw [(hv.hasFDerivAt.const_mul c).fderiv];simp;ring
def mul (ht:0<t) (hs:0<s.2):Pulse p m s (fun y=>t*A y) where
  U z:=t*h.U z
  b y:=t*h.b y
  zero:=by rw [h.zero,mul_zero]
  smooth z hz:=contDiffAt_const.mul (h.smooth z hz)
  endpt:=by rw [h.endpt,mul_zero]
  fine y hy:=contDiffAt_const.mul (h.fine y hy)
  fall:=by
    rw [(((h.fine _ hs).differentiableAt (by norm_num)).hasDerivAt.const_mul t).deriv]
    exact mul_neg_of_pos_of_neg ht h.fall
  value y hy hu:=(h.value y hy hu).imp (fun h=>mul_pos ht h)
    (fun h=> ⟨by rw [h.1,mul_zero],h.2⟩)
  bill z hz:=by
    rw [op_scale ((h.smooth _ hz).differentiableAt (by norm_num))]
    linear_combination t*h.bill z hz
end Pulse
end Transfer
end Chambers.Crest