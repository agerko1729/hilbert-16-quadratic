import StrandClimb261

/-! The weak conditional integral is the derivative
    of the actual saddle splitting. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
namespace Route
open ChamberWeakPath (Family curve)
open ChamberWeakWall (Wall)
open Wire (Way ride spin scaled back Panel Split)
variable {c:Knot v} {j:ℝ}
variable (k:Wall (decode v)) (L:Way a c j) (X:ℝ)
def hit (hj:j^2=1) {S:Set ℝ} (hs:∀ t∈S,j*t≤0):(family k L X hj hs).Hit 0 where
  time s:=j*L.time (walk k X s)
  base:=by simp [L.base]
  smooth:=by
    have hd:=L.reg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv k X) (begin_walk k X).symm
    exact (hd.const_mul _).differentiableAt
  section_eq:=by
    have ht:Tendsto (walk k X) (𝓝 0) (𝓝 v):=by simpa using (walk_deriv k X).continuousAt.tendsto
    filter_upwards [ht.eventually L.hit] with w hw
    simpa only [family,path,comp_apply,chartLine,spin hj,ride,mul_zero] using hw
  unique_at:=by
    have ht:Tendsto (chartLine k X j) (𝓝 (0,0)) (𝓝 (v,0)):=by
      simpa using (chart_reg k X j 0).continuousAt.tendsto
    filter_upwards [ht.eventually L.unique] with w hw
    change (L.g (chartLine k X j w)).1 = (c.z 0).1 ↔ j*L.time (walk k X w.1)=w.2
    rw [←back hj]
    simpa only [ride,mul_zero,chartLine] using hw
theorem read_height (hj:j^2=1) {S:Set ℝ} (hs:∀ t∈S,j*t≤0) (s:ℝ):
    (family k L X hj hs).height (hit k L X hj hs).time s = L.height (walk k X s):=by
  simp only [Family.height,hit,family,path,comp_apply,chartLine,spin hj,Strand.Slice.height]

theorem derivative (s:Split v c):HasDerivAt (s.gap ∘ walk k X) (ChamberWeakPath.rate c X) 0:=by
  have hj:(-1:ℝ)^2=1:=by norm_num
  have hk:(1:ℝ)^2=1:=by norm_num
  have hm:∀ t∈Ici (0:ℝ),(-1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have hn:∀ t∈Iic (0:ℝ),(1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have h₁:Tendsto (fun t:ℝ=>(-1:ℝ)*t) atTop atBot:=by simpa using tendsto_neg_atTop_atBot (G:=ℝ)
  have h₂:Tendsto (fun t:ℝ=>(1:ℝ)*t) atBot atBot:=by simp only [one_mul];exact tendsto_id
  have hh:=(ChamberWeakPath.splits k c X _ _ (bounded k s.left X hj hm h₁) (bounded k s.right X hk hn h₂)).2.2
    (hit k s.left X hj hm) (hit k s.right X hk hn)
  simpa only [read_height,Wire.Split.gap,comp_def] using hh

theorem measure (p:Panel v c):HasDerivAt (p.gap ∘ walk k X) (ChamberWeakPath.rate c X) 0:=by
  have ht:=(p.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv k X) (begin_walk k X).symm)
  rw [p.derivative] at ht
  refine ht.congr_deriv ?_
  exact (p.S.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv k X) (begin_walk k X).symm).unique
    (derivative k X p.S)

theorem remove (hw:Well (decode v)) (he:ChamberLoopMass.General (decode v)) (hi:circuit (F v)):
    ∃ x∈Ioo 0 (ChamberWeakPath.bound (decode v)),∃c:Knot v,∃p:Panel v c,deriv (p.gap ∘ walk k x) 0<0:=by
  obtain ⟨m,hm,hc⟩:=hw.curl hi
  obtain ⟨z⟩:=hm.curve hw hc
  obtain ⟨c,_,hc,_,hk,_⟩:=ChamberSingleLoop.general he z
  obtain ⟨p⟩:=Wire.make hm hw hc hk.2.1
  obtain ⟨x,hx,hd,_⟩:=ChamberWeakPath.variation k c
  exact ⟨x,⟨hx.1,hx.2.1⟩,c,p,(measure k x p).deriv.trans_lt hd⟩
end Route
end Chambers.Sct.Jump.Fade
