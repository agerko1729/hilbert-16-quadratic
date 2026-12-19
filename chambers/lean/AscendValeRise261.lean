import AscendValeRaise261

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

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

variable {i : ℝ}

def liftTime (i : ℝ) (z : Patch) := -depth z/(z.2.1+i)
theorem raise_depth (z : Patch) (s : ℝ) : depth (straight (raise i) (z,s)) = depth z + s*(z.2.1+i) := by
  simp [depth,straight,raise,height,form,base,ceiling,Params.t];ring

theorem liftTime_start (h : Mark p) : liftTime i (code p)=0 := by simp [liftTime,depth_zero h]
theorem depth_reg (h : Index p) : AnalyticAt ℝ depth (code p) :=
  analyticAt_snd.comp ((Germ.mark_reg h).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
theorem time_reg (h : Mark p) (hi : 0 < i) : ContinuousAt (liftTime i) (code p) :=
  (depth_reg h.toArea.toIndex).continuousAt.neg.div (continuousAt_snd.fst.add continuousAt_const)
    (add_pos h.range.1 hi).ne'
theorem time_pos {z : Patch} (ha : 0<z.2.1) (hi : 0 < i) (hd : depth z<0) :
    0<liftTime i z := div_pos (neg_pos.mpr hd) (add_pos ha hi)
theorem time_depth {z : Patch} (ha : 0<z.2.1) (hi : 0 < i) :
    depth (straight (raise i) (z,liftTime i z))=0 := by
  rw [raise_depth,liftTime,div_mul_cancel₀ _ (add_pos ha hi).ne',add_neg_cancel]
theorem time_below {z : Patch} (ha : 0<z.2.1) (hi : 0 < i) (ht : s<liftTime i z) :
    depth (straight (raise i) (z,s))<0 := by
  rw [raise_depth]
  linarith only [(lt_div_iff₀ (add_pos ha hi)).mp ht]

theorem raise_bright (h : Mark p) (ha : Pin p (vertex p) a)
    (h₅ : 5<Focused.strength p) (he : Hopf.first (model p) (vertex p)=0) (hi : 0 < i) :
    ∀ᶠ z : (ℝ × Patch) × ℝ in 𝓝 ((0,code p),0),
      Cross (form z.1.2) (a z.1.2) z.1.1 → 0<z.2 →
        0<δ (form (straight (raise i) (z.1.2,z.2))) (a (straight (raise i) (z.1.2,z.2))) z.1.1 := by
  obtain ⟨H⟩ := (point_trace h).sectionFlow
  let x : ℝ × Patch := (0,code p)
  let U : (ℝ × Patch) × ℝ → ℝ × Patch := fun z => (z.1.1,straight (raise i) (z.1.2,z.2))
  let T := fun z:ℝ × Patch=>depth z.2+z.1^2*Germ.tuned a H z
  have ho' (z) : U (z,0)=z := by simp [U]
  have hU : ContDiffAt ℝ 1 U (x,0) := by unfold U straight;fun_prop
  have hT : ContDiffAt ℝ 1 T (U (x,0)) := by
    rw [ho']
    have hv := (depth_reg h.toArea.toIndex).contDiffAt (n:=1)
    exact (hv.comp (f:=Prod.snd) x contDiffAt_snd).add ((contDiffAt_fst.pow 2).mul (Germ.tuned_reg h ha))
  have hp : (fun t => T (U (x,t)))=fun t=>t*(p.A+i) := by
    funext t
    simp only [T,U,x,zero_pow (by decide : 2≠0),zero_mul,add_zero,raise_depth,depth_zero h,zero_add];rfl
  have hv : 0<deriv (fun t=>T (U (x,t))) 0 := by
    rw [hp,((hasDerivAt_id' (0:ℝ)).mul_const _).deriv,one_mul];exact add_pos h.range.1 hi
  have hs := signed_c₁ (b:=true) (hT.comp (x,0) hU) hv
  have hu : Tendsto U (𝓝 (x,0)) (𝓝 x) := by simpa only [ho'] using hU.continuousAt.tendsto
  have hc := Germ.formula h ha H h₅ he
  filter_upwards [hs,hu.eventually hc,continuousAt_fst.eventually hc] with z hs ha hb hy ht
  have hp := hy.ray.pos
  obtain ⟨hx,h₁⟩ := ha hp
  obtain ⟨hw,h₂⟩ := hb hp
  have hz : δ (form z.1.2) (a z.1.2) z.1.1=0 := sub_eq_zero.mpr hy.fix
  rw [hz,eq_comm,mul_eq_zero] at h₂
  have he : T z.1=0 := h₂.resolve_left (mul_pos hp hw).ne'
  have hl : 0<T (U z) := by simpa [signed,ho',he] using hs ht
  exact h₁.symm ▸ mul_pos (mul_pos hp hx) hl

end Chambers.Ascend.Basin.Vale
