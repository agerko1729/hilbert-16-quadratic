import ShoalKey261
/-! The implicit coordinates are centered on
    the order-two wall and recover every sufficiently
    small periodic launch, including collapsing ones. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (tone rebuilt tone_eq Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)

open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Patch
open RootsChart (coeff cut Smooth cut_smooth)
variable (k:Peak v a) (hq:Quint v) {H:Signed (decode v).field (a v)} (s:Solve H)
include k hq
theorem Solve.sheet_eq:∀ᶠ z in 𝓝 (axis v),s.map (floor z)=tower z:=by
  have hk:=proper k.well k.excess hq
  have ht:ContinuousAt ink (axis v):=hk.domain.smooth.continuousAt.snd.snd.fst
  have hh:Tendsto (fun z=>(floor z,ink z)) (𝓝 (axis v)) (𝓝 (tip v)):=by
    have hd:ContinuousAt (fun z=>(floor z,ink z)) (axis v):=by unfold floor;fun_prop
    have he:(floor (axis v),ink (axis v))=tip v:=by rw [matchesE k hq];rfl
    rw [←he];exact hd.tendsto
  have hg:Tendsto (fun z=>(z,ink z)) (𝓝 (axis v)) (𝓝 (base v)):=by
    unfold base;rw [←matchesE k hq];exact continuousAt_id.prodMk ht
  filter_upwards [hh.eventually s.unique,hg.eventually (linear k hq H)] with z hh hl
  have hp:problem H (floor z,ink z)=0:=by
    simp only [problem,put,rod,bias,gain,floor,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,sub_zero]
    rw [hl,sub_self,zero_mul]
  have he:s.e (floor z)=ink z:=hh hp
  unfold floor at he
  simp only [Solve.map,Solve.chart,he,put,rod,bias,floor,Prod.fst_zero,Prod.snd_zero,mul_zero,form,tower]

omit k hq
def back (w:Node):Book:=((base w.2,w.1),tone w.2)
def key (H:Signed (decode v).field (a v)) (w:Node):Key:=
  (axis w.2,(w.1,-W H (back w).1/J H (back w)),0)
@[simp] theorem back_form (w:Node):form (back w)=w.2:=rebuilt _
include k hq
theorem back_zero:back (0,v)=zero v:=by
  have he:tone v=0:=by rw [tone_eq k.q k.well.mode.1];exact (proper k.well k.excess hq).1.root
  simp [back,zero,he]
theorem back_tends:Tendsto back (𝓝 (0,v)) (𝓝 (zero v)):=by
  have he:1+2*v.1.1≠0:=by linarith only [k.q]
  have hg:ContinuousAt back (0,v):=by
    unfold back base tone cap axis canvas ChamberWeakPath.jh Params.t
    fun_prop (disch:=assumption)
  rw [←back_zero k hq];exact hg.tendsto
theorem key_tends (H:Signed (decode v).field (a v)):Tendsto (key H) (𝓝 (0,v)) (𝓝 (locus v)):=by
  have ht:=back_tends k hq
  have hw:ContinuousAt (fun z:Book=>-W H z.1/J H z) (zero v):=
    (((W_reg k hq H 1).continuousAt.comp (f:=Prod.fst) (x:=zero v) continuousAt_fst).neg).div
      (J_reg k hq H 1).continuousAt (margin k hq H).ne'
  have hg:Tendsto (fun w:Node=>-W H (back w).1/J H (back w)) (𝓝 (0,v)) (𝓝 0):=by
    simpa only [comp_def,zero,W_base k hq H,neg_zero,zero_div] using hw.tendsto.comp ht
  have ha:ContinuousAt (fun w:Node=>axis w.2) (0,v):=by unfold axis;fun_prop
  exact ha.tendsto.prodMk_nhds ((continuousAt_fst.tendsto.prodMk_nhds hg).prodMk_nhds tendsto_const_nhds)

theorem Solve.recovery:∀ᶠ w:Node in 𝓝 (0,v),Hit a w.2 w.1 → 0<(decode w.2).α →
    s.map (key H w)=w.2 ∧ bias (key H w)<0:=by
  have ht:=back_tends k hq
  have he:Tendsto (fun w:Node=>(key H w,w.2.2.2.1)) (𝓝 (0,v)) (𝓝 (tip v)):=
    (key_tends k hq H).prodMk_nhds continuousAt_snd.snd.snd.fst.tendsto
  filter_upwards [ht.eventually (phys k hq H),ht.eventually (factor k hq H),
    ht.eventually ((J_reg k hq H 1).continuousAt.eventually_const_lt (margin k hq H)),
    he.eventually s.unique,continuousAt_snd.eventually (range_near k.well.mode)] with w hp hf hj he hg hm ha
  have ht:=hp hm.ray.pos
  rw [back_form] at ht
  have h₀:D a (w.1,w.2)=0:=sub_eq_zero.mpr hm.fix
  have h₁:gap H (back w)=0:=(mul_eq_zero.mp (ht.symm.trans h₀)).resolve_left hm.ray.pos.ne'
  have h₂:w.1^2*bias (key H w)=tone w.2:=by
    change w.1^2*(-W H (back w).1/J H (back w))=tone w.2
    rw [←mul_div_assoc,div_eq_iff hj.ne']
    change gap H (back w)=tone w.2*J H (back w)+w.1^2*W H (back w).1 at hf
    linarith only [hf,h₁]
  have hu:put (key H w,w.2.2.2.1)=back w:=by
    change ((base w.2,w.1),w.1^2*bias (key H w))=back w
    rw [h₂];rfl
  have hsol:problem H (key H w,w.2.2.2.1)=0:=by
    rw [problem,hu]
    change W H (back w).1+(-W H (back w).1/J H (back w))*J H (back w)-0=0
    rw [div_mul_cancel₀ _ hj.ne'];ring
  have hh:s.e (key H w)=w.2.2.2.1:=he hsol
  refine ⟨by rw [Solve.map,Solve.chart,hh,hu,back_form],?_⟩
  have hA:=hg.1
  rw [Params.α,←tone_eq hg.2.2.1 hg.1,div_pos_iff_of_pos_right (by positivity),neg_pos,←h₂] at ha
  exact neg_of_mul_neg_right ha (sq_nonneg _)
end Patch

end Chambers.Sct.Jump.Shoal
