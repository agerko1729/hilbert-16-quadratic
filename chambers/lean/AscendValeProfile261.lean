import AscendValeRates261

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

namespace Scalar
variable {x y i : ℝ}

def g (p : Params) := 1/p.k
def l (p : Params) := (p.A-1)/p.q
def m0 (p : Params) := p.A/(1+p.q)
def d (p : Params) (y : ℝ) := g p*y+l p+m0 p/y
def speed (p : Params) (y : ℝ) := -p.γ*d p y+p.θ*y-p.β*y/(1+y)
def b1 (p : Params) := l p*p.θ+g p*p.β
def c1 (p : Params) := 2*p.θ*m0 p-2*p.β*g p
def minus (p : Params) := l p-g p-m0 p
def T (p : Params) (y : ℝ) :=
  b1 p*y+c1 p-p.β*minus p*((1+2*p.q)/(1+y)-1/(1+y)^2)

theorem T_C (hy : 0<y) : ContDiffAt ℝ 2 (T p) y := by unfold T;fun_prop (disch:=positivity)
theorem d_C (hy : 0<y) : ContDiffAt ℝ 2 (d p) y := by unfold d;fun_prop (disch:=positivity)
theorem r_C (hy : 0<y) : ContDiffAt ℝ 2 (speed p) y := by unfold speed d;fun_prop (disch:=positivity)
theorem ratio (hy : 0<y) :
    T p y/y = b1 p-(-c1 p)/y-p.β*minus p*(2*p.q/(y*(1+y))+1/(1+y)^2) := by
  unfold T;field_simp;ring

variable (h : Mark p) (hq : 0<p.q)
include h hq

theorem factors : 0<g p ∧ 0<l p ∧ 0<m0 p ∧ 0<minus p := by
  have hk := h.k_pos
  have hb := h.toArea.large
  have he : 0<p.A-1 := by linarith
  have ha : 0<p.A := h.toArea.pos
  refine ⟨by unfold g;positivity,by unfold l;positivity,by unfold m0;positivity,?_⟩
  have hc : 0<p.A*p.k-(1+p.q) := by
    have hu := mul_lt_mul_of_pos_right hb hk
    unfold Params.k at hu ⊢
    linarith only [hu,h.high]
  have hv : minus p=(p.A*p.k-(1+p.q))/(p.q*p.k*(1+p.q)) := by
    unfold minus g l m0;field_simp
    unfold Params.k;ring
  rw [hv];positivity

theorem c_neg : c1 p<0 := by
  have hk := h.k_pos
  have hθ := h.theta
  have hβ := hθ.trans h.toArea.back
  have ha := h.toArea.pos
  have hl : p.A*p.θ<p.β := by linarith only [h.beta,mul_pos ha hθ,hθ]
  have hu : p.k<1+p.q := by unfold Params.k;linarith
  unfold c1 g m0;field_simp
  nlinarith only [mul_lt_mul_of_pos_right hl hk,mul_lt_mul_of_pos_left hu hβ]

theorem ratio_mono : StrictMonoOn (fun y=>T p y/y) (Ioi 0) := by
  have hb := h.theta.trans h.toArea.back
  have hd := (factors h hq).2.2.2
  intro x hx y hy hxy
  change 0<x at hx
  change 0<y at hy
  dsimp only
  rw [ratio hx,ratio hy]
  have hl : -c1 p/y< -c1 p/x := by gcongr;exact neg_pos.mpr (c_neg h hq)
  have hu : 2*p.q/(y*(1+y))+1/(1+y)^2≤2*p.q/(x*(1+x))+1/(1+x)^2 := by gcongr
  linarith only [hl,mul_le_mul_of_nonneg_left hu (mul_pos hb hd).le]

theorem relation (hy : 0<y) : T p y=
    d p y*(p.k*p.θ*y-p.β*y*(p.k-p.q*y)/(1+y)^2)-p.h y*(p.θ*y-p.β*y/(1+y)) := by
  have hk := h.k_pos
  unfold T b1 c1 minus d g l m0 Params.h
  field_simp
  unfold Params.k;ring

theorem start : 0≤T p p.A := by
  obtain ⟨hg,hl,hm,_⟩ := factors h hq
  have ha := h.toArea.pos
  have hk := h.k_pos
  have hh : p.h p.A=0 := by simp [Params.h]
  rw [relation h hq ha,hh,zero_mul,sub_zero]
  have he : p.k*p.θ*p.A-p.β*p.A*(p.k-p.q*p.A)/(1+p.A)^2=p.k*p.A*(p.θ-p.β*p.f p.p) := by
    unfold Params.f Params.p
    field_simp
    unfold Params.k;ring
  rw [he]
  have ht := sub_nonneg.mpr h.cut
  unfold d;positivity

end Scalar
end Chambers.Ascend.Basin.Vale
