import StrandSector261

/-! The Melnikov rows of the normalized
    upper loop are derivatives of the actual
    analytic stable-minus-unstable splitting. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open ChamberEndpointVariation (outer Splits)
variable {v:Site} {c:Knot v} {j:ℝ} {a:Site→Plane}
variable (L:Way a c j) (X:Column)
theorem back (hj:j^2=1) {r s:ℝ}:r=j*s ↔ j*r=s:=by
  constructor
  · intro he;rw [he,spin hj]
  intro he;rw [←he,spin hj]
def hit (hj:j^2=1) {S:Set ℝ} (hs:∀ t∈S,j*t≤0):(family L X hj hs).Hit 0 where
  time s:=j*L.time (walk v X s)
  base:=by simp [L.base]
  smooth:=by
    have hd:=L.reg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv v X) (begin_walk v X).symm
    exact (hd.const_mul _).differentiableAt
  section_eq:=by
    have ht:Tendsto (walk v X) (𝓝 0) (𝓝 v):=by simpa using (walk_deriv v X).continuousAt.tendsto
    filter_upwards [ht.eventually L.hit] with w hw
    simpa only [family,path,comp_apply,chartLine,spin hj,ride,mul_zero] using hw
  unique_at:=by
    have ht:Tendsto (chartLine v X j) (𝓝 (0,0)) (𝓝 (v,0)):=by
      simpa using (chart_reg v X j).continuous.tendsto (0,0)
    filter_upwards [ht.eventually L.unique] with w hw
    change (L.g (chartLine v X j w)).1 = (c.z 0).1 ↔ j*L.time (walk v X w.1)=w.2
    rw [←back hj]
    simpa only [ride,mul_zero,chartLine] using hw
theorem read_height (hj:j^2=1) {S:Set ℝ} (hs:∀ t∈S,j*t≤0) (s:ℝ):
    (family L X hj hs).height (hit L X hj hs).time s = L.height (walk v X s):=by
  simp only [Family.height,hit,family,path,comp_apply,chartLine,spin hj,Strand.Slice.height]
structure Split (v:Site) (c:Knot v) where
  a:Site→Plane
  info:Data v a c
  left:Way a c (-1)
  right:Way a c 1
  law:Splits c
theorem build {m:Plane} (h:Crest v m) (hw:Well (decode v)) (hc:(decode v).A+c.h=m.2)
    (he:Splits c):Nonempty (Split v c):=by
  obtain ⟨a,ha⟩:=data h hw hc
  exact ⟨⟨a,ha,(ha.way (j:= -1) (by norm_num)).some,(ha.way (j:=1) (by norm_num)).some,he⟩⟩

namespace Split
variable (s:Split v c)
def gap (w:Site):=s.left.height w-s.right.height w
theorem analytic:AnalyticAt ℝ s.gap v:=s.left.analytic.sub s.right.analytic
theorem zero:s.gap v=0:=by simp [gap,s.left.zero,s.right.zero,ride]
theorem derivative (X:Column):HasDerivAt (s.gap ∘ walk v X) (outer c X) 0:=by
  have hj:(-1:ℝ)^2=1:=by norm_num
  have hk:(1:ℝ)^2=1:=by norm_num
  have hm:∀ t∈Ici (0:ℝ),(-1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have hn:∀ t∈Iic (0:ℝ),(1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have h₁:Tendsto (fun t:ℝ=>(-1:ℝ)*t) atTop atBot:=by simpa using tendsto_neg_atTop_atBot (G:=ℝ)
  have h₂:Tendsto (fun t:ℝ=>(1:ℝ)*t) atBot atBot:=by simp only [one_mul];exact tendsto_id
  have hh:=(s.law X _ _ (bounded s.left X hj hm h₁) (bounded s.right X hk hn h₂)).2.2
    (hit s.left X hj hm) (hit s.right X hk hn)
  simpa only [read_height,gap,comp_def] using hh
theorem measure (X:Column):fderiv ℝ s.gap v (vector X)=outer c X:=
  (s.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv v X) (begin_walk v X).symm).unique
    (s.derivative X)
end Split
end Chambers.Sct.Jump.Wire
