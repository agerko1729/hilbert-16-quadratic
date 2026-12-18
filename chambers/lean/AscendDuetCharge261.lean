import AscendDuetBalance261
import AscendDuetFocal261

/-! A first integral of the compensated tilt. Squared
    distance in this coordinate lets us exclude a septic
    contact while climbing the ordinary weak-pair sheet. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Shelf (Site grade room scale red step velocity rates balance)
variable {p : Params} {v : Site} {b c : ℝ}

def weightA (p : Params) (a : ℝ) := Real.exp ((p.k*Real.log a-2*Real.log (room p a))/(1+p.q))
def reserve (p : Params) := (red p p.A p.e-p.θ)*weightA p p.A
def test (b c : ℝ) (v : Site) := (reserve (param v)-b)^2+c*v.2.1

theorem weightD (h : Flat p) :
    HasDerivAt (weightA p) (weightA p p.A*p.k/(p.A*p.direction.A)) p.A := by
  have ha := h.pos
  have hq := h.left
  have hk := h.room
  have hr : HasDerivAt (room p) (-p.k) p.A := by
    unfold Shelf.room
    simpa  using (((hasDerivAt_id' p.A).const_mul p.k).const_sub (1+p.q))
  apply ((((Real.hasDerivAt_log ha.ne').const_mul p.k).fun_sub ((hr.log hk.ne').const_mul 2)).div_const
    (1+p.q)).exp.congr_deriv
  rw [step]
  unfold weightA
  field_simp
  unfold Shelf.room Params.k;ring

theorem test_reg (h : Flat (param v)) : AnalyticAt ℝ (test b c) v := by
  have ha : 0<v.2.1 := h.pos
  have hq : 0<v.1.1 := h.left
  have hk : 0<1-v.1.1 := left_k h.toLargerSide
  have hr : 0<1+v.1.1-(1-v.1.1)*v.2.1 := h.room
  apply ContDiffAt.analyticAt
  unfold test reserve weightA Shelf.room red Params.θ Params.k Params.t param Shelf.form
  fun_prop (disch:=positivity)

theorem reserveD (h : Flat (param v)) (z : ℝ) :
    HasDerivAt (fun t => reserve (param (Shelf.glide (param v).direction.A z v t)))
      ((z-balance (param v))*scale (param v) (param v).A*weightA (param v) (param v).A) 0 := by
  let p := param v
  let f := fun t => base (param (Shelf.glide p.direction.A z v t))
  let d := velocity p 1 z
  have hf : HasDerivAt f d 0 := by
    have hv := rates h.toLargerSide h.focus h.room 1 z
    rw [one_mul] at hv
    exact hv
  have h₀ : f 0=base p := by simp [f,p]
  have ha : HasDerivAt (fun t => (f t).1) d.1 0 := hf.fst
  have hb : HasDerivAt (fun t => (f t).2.1) d.2.1 0 := hf.snd.fst
  have hq : 0<p.A := h.pos
  have hi : 0<p.direction.A := Shelf.advance h.toLargerSide h.room
  have he : HasDerivAt (fun t=>red p (f t).1 (f t).2.1)
      (-p.k*p.θ-p.β/(1+p.A)+z*scale p p.A) 0 := by
    apply ((((ha.const_sub 1).const_mul (p.C+(1+p.q)*p.t^2)).fun_sub hb)).congr_deriv
    have hr := Shelf.red_rate (p:=p) h.toLargerSide h.focus
    simp only [d,velocity,one_mul]
    linarith only [hr]
  have hg : HasDerivAt (fun t=>weightA p (f t).1) (weightA p p.A*p.k/p.A) 0 := by
    apply ((weightD (p:=p) h).comp_of_eq 0 ha (by rw [h₀];rfl)).congr_deriv
    simp only [d,velocity,one_mul]
    field_simp
  change HasDerivAt (fun t=>(red p (f t).1 (f t).2.1-p.θ)*weightA p (f t).1)
      ((z-balance p)*scale p p.A*weightA p p.A) 0
  apply ((he.sub_const _).fun_mul hg).congr_deriv
  simp only [h₀,base,Shelf.red_eq (p:=p) h.focus]
  have := Shelf.scale_pos p p.A
  rw [balance,Shelf.grade_eq (p:=p) h.focus]
  unfold score
  field_simp
  unfold Params.k;ring

theorem test_gain (h : Flat (param v)) (hc : 0<c) :
    ∀ᶠz in 𝓝 (balance (param v)),∀ᶠw in 𝓝 (v,(0:ℝ)),0<w.2 →
      test b c w.1<test b c (Shelf.glide (param v).direction.A z w.1 w.2) := by
  let p := param v
  let d := fun z=>2*(reserve p-b)*((z-balance p)*scale p p.A*weightA p p.A)+c*p.direction.A
  have hv : 0<d (balance p) := by
    simpa [d] using mul_pos hc (Shelf.advance h.toLargerSide h.room)
  have hk : Continuous d := by unfold d;fun_prop
  filter_upwards [hk.continuousAt.eventually_mem (Ioi_mem_nhds hv)] with z hz
  let G := fun w : Site × ℝ => Shelf.glide p.direction.A z w.1 w.2
  have hreg : AnalyticAt ℝ G (v,0) := Shelf.regular h.toLargerSide h.room _ _
  have h₀ : G (v,0)=v := Shelf.same _ _ _
  have hh := test_reg (b:=b) (c:=c) h
  rw [←h₀] at hh
  have ha := hh.comp hreg
  have he : HasDerivAt (fun t=>test b c (G (v,t))) (d z) 0 := by
    apply (((((reserveD h z).sub_const b).fun_pow 2).fun_add
      ((((hasDerivAt_id' (0:ℝ)).const_mul p.direction.A).const_add p.A).const_mul c))).congr_deriv
    simp [d,p]
  have he' : 0<deriv (fun t=>(test b c ∘ G) (v,t)) 0 := he.deriv.symm ▸ hz
  filter_upwards [strict_step ha he'] with w hw ht
  simpa only [Function.comp_apply,G,Shelf.same] using hw ht

end Chambers.Ascend.Duets
