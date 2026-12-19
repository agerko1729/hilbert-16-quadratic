import SkiesMiddleDilation261

/-! Damping comparison for transported trajectories. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Stretch
open Chambers.Affine Wheel Trine
variable {w z : Data} {X U t l : ℝ} {x : ℝ→Plane}

def ratio (w z : Data) (X : ℝ) := (factor w z X^2-1)/(2*(w.A-X)*factor w z X)
def pace (w z : Data) (X U l : ℝ) : Plane := (l*(factor w z X*V w X U+adjust w z X U*U),l*(factor w z X*U/X))

namespace Wide
variable (h : Wide w z)
include h
theorem dfac (hb : X≤w.B) : HasDerivAt (factor w z) (ratio w z X) X := by
  have ha := sub_pos.mpr (hb.trans_lt (h.early.hA.trans_le h.bigger))
  have he := ((hasDerivAt_const X z.A).sub (hasDerivAt_id' X)).div
    ((hasDerivAt_const X w.A).sub (hasDerivAt_id' X)) (h.base hb).ne'
  apply (he.sqrt (div_pos ha (h.base hb)).ne').congr_deriv
  change ((0-1)*(w.A-X)-(z.A-X)*(0-1))/(w.A-X)^2/(2*factor w z X)=_
  unfold ratio
  rw [←h.square hb]
  field_simp [(h.base hb).ne',(h.pos hb).ne'];ring

theorem work (hx : 0<X) (hb : X≤w.B) (hh : x t=point z X (factor w z X*U))
    (hw : x t∈well w) (hd : HasDerivAt x (l • vel (core z) (x t)) t) :
    HasDerivAt (back w z ∘ x) (pace w z X U l) t := by
  let r := factor w z X
  have hp : 0<r := h.pos hb
  have hz : (x t).2+1/w.C=1/X := by rw [hh,h.path_id,point];dsimp;ring
  have hv : Z w (x t)=X := by rw [Z_val hw,hz,one_div_one_div]
  have hU : speed w (x t)=r*U := by unfold speed;rw [hv,hh,h.path_id,point];dsimp [r];ring
  rw [hh,formula h.late h.new hx.ne'] at hd
  have hh₁ : HasDerivAt (fun u=>(x u).1) (l*V z X (r*U)) t := hd.fst
  have hh₂ : HasDerivAt (fun u=>(x u).2) (l*(r*U/X)) t := hd.snd
  have hf : (Z w ∘ x) =ᶠ[𝓝 t] (fun u => 1/((x u).2+1/w.C)) :=
    (hd.continuousAt.eventually_mem (open_well.mem_nhds hw)).mono fun _ hu=>Z_val hu
  have hhZ : HasDerivAt (Z w ∘ x) (-l*X*r*U) t := by
    apply (((hasDerivAt_const t 1).div (hh₂.add_const (1/w.C))
      (show (x t).2+1/w.C≠0 by rw [hz];positivity)).congr_of_eventuallyEq hf).congr_deriv
    change (0*((x t).2+1/w.C)-1*_)/((x t).2+1/w.C)^2=_
    rw [hz];field_simp;ring
  have hhU : HasDerivAt (speed w ∘ x) (l*V z X (r*U)+(-l*X*r*U)) t :=
    (hh₁.sub_const w.C).add hhZ
  have hhR := (h.dfac hb).comp_of_eq t hhZ hv.symm
  have he := (hhU.div hhR (show factor w z (Z w (x t))≠0 by rw [hv];exact hp.ne')).sub hhZ
  have hc : HasDerivAt (fun u=>(back w z (x u)).1) (l*(r*V w X U+adjust w z X U*U)) t := by
    apply (he.add_const w.C).congr_deriv
    simp only [comp_apply,hv,hU]
    change ((l*V z X (r*U)+(-l*X*r*U))*r-r*U*(ratio w z X*(-l*X*r*U)))/r^2-(-l*X*r*U)=_
    have hg : adjust w z X U=T z X-r*T w X+X*ratio w z X*U := by unfold adjust ratio r;ring
    rw [hg,V,V,h.force,h.k,show z.A-X=r^2*(w.A-X) from (h.square hb).symm]
    field_simp;ring
  exact hc.prodMk hh₂

def rateAlong (w z : Data) (y : ℝ→Space) (u : ℝ) :=
  pace w z (Z w (affine (y u))) (speed w (back w z (affine (y u)))) (y u).2
variable {y : ℝ→Space}
theorem moves (hy : Trajectory (core z) y) (ht : 0<(y t).2) (hw : affine (y t)∈well w) :
    HasDerivAt (back w z ∘ affine ∘ y) (rateAlong w z y t) t := by
  have he := h.rep_forward (q:=back w z (affine (y t))) hw
  rw [h.undo] at he
  exact h.work (Z_pos h.early _) (Z_le h.early _) he hw (hy.affine_rate ht.ne')
theorem cPace {X U l : ℝ→ℝ} (hx : ContinuousAt X t) (hu : ContinuousAt U t) (hl : ContinuousAt l t)
    (hn : 0<X t) (hv : X t≤w.B) : ContinuousAt (fun s=>pace w z (X s) (U s) (l s)) t := by
  have he : ContinuousAt (fun s=>factor w z (X s)) t := (h.dfac hv).continuousAt.comp hx
  have hh := (h.base hv).ne'
  have hr := (h.pos hv).ne'
  unfold pace V adjust T G D S
  fun_prop (disch:=positivity)
theorem smooth (hy : Trajectory (core z) y) (ht : 0<(y t).2) (hw : affine (y t)∈well w) :
    DifferentiableAt ℝ (back w z ∘ affine ∘ y) t ∧ ContinuousAt (deriv (back w z ∘ affine ∘ y)) t := by
  have hv := (hy.affine_rate ht.ne').continuousAt
  have he : deriv (back w z ∘ affine ∘ y) =ᶠ[𝓝 t] rateAlong w z y := by
    filter_upwards [hv.eventually_mem (open_well.mem_nhds hw)] with u hu
    exact (h.moves hy (hy.height_pos ht u) hu).deriv
  have hp : ContinuousAt (rateAlong w z y) t := h.cPace ((Z_cont h.early).continuousAt.comp hv)
    ((h.speed_cont.comp h.bcont).continuousAt.comp hv) hy.cont.snd.continuousAt (Z_pos h.early _) (Z_le h.early _)
  exact ⟨(h.moves hy ht hw).differentiableAt,hp.congr_of_eventuallyEq he⟩
theorem compare (hx : 0<X) (hB : X≤w.B) (hU : U≤G w X*(w.A-X)) (hl : 0≤l) :
    0≤wedge (vel (core w) (point w X U)) (pace w z X U l) := by
  rw [formula h.early h.old hx.ne']
  have he : wedge (V w X U,U/X) (pace w z X U l) = l*U^2/X*(-adjust w z X U) := by
    unfold pace wedge;ring
  rw [he];exact mul_nonneg (div_nonneg (mul_nonneg hl (sq_nonneg _)) hx.le) (neg_nonneg.mpr (h.damping hx hB hU))

end Wide
end Chambers.Skies.Median.Stretch