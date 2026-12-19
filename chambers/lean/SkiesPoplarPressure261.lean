import SkiesPoplarBulge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Poplar
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (speed pull)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

open Bautin.Sky (off dip g res)
open Bautin.Sky.Pull (Q_D Qy)
open FourCycles.Confinement (c₁ c₂)
variable {v:Flight p}

open Bautin.Sky.Pull (Rm RV QV)
open Yew (factor)
open Dune.Course (Lift)
open Larch.Dent (cut lip cuff arc width shut)
variable {a b r:ℝ}

open Bautin.Sky.Pull (recoil)
def push (p:Params) (a r t:ℝ):Params:={p with C:=p.C-t,e:=p.e+2*a*t,j:=p.j+(r-a^2)*t}
@[simp] theorem push_zero (p:Params) (a r:ℝ):push p a r 0=p:=by simp [push]
theorem again (p:Params) (a r s t:ℝ):push (push p a r s) a r t=push p a r (s+t):=by
  unfold push;congr 1 <;>dsimp <;>ring
theorem force (p:Params) (a r t y:ℝ):(push p a r t).R y=p.R y+t*(r-(y-a)^2):=by
  simp only [Params.R,push,Params.xNull];ring
def error (v:Flight p) (a y:ℝ):=recoil p 0 (bend v a y) (shift v a y) y
theorem load (v:Flight p) (ha:0<a) (hy:0<y) (s r t:ℝ):
    (cushion v ha).load (push p a r (-t)) (t*s) y=t*((y-a)^2-r+s*amount v a y+t*s^2*error v a y):=by
  let l:=cushion v ha
  have he:l.load (push p a r (-t)) (t*s) y=t*((y-a)^2-r)+l.load p (t*s) y:=by
    unfold Lift.load
    rw [show ∀m,Flight.run (push p a r (-t)) m y=Flight.run p m y from fun _=>rfl]
    simp only [Bautin.Sky.res,Bautin.Sky.off,Bautin.Sky.dip,Bautin.Sky.g,Params.k,push]
    ring
  rw [he,l.press (d:=0) rfl rfl (by simp) hy,bill v ha hy]
  simp only [Prod.fst_zero,Prod.snd_zero]
  change _ + (_ + _ + _ + (t*s)^2*error v a y)=_;ring
theorem limit (v:Flight p) (ha:0<a):∃M:ℝ,∀y, M≤error v a y:=by
  have he:ContinuousOn (error v a) (Larch.Dent.arc a):=by
    intro y hy
    have hh:0<y:=(half_pos ha).trans_le hy.1
    have hf:ContinuousAt (bend v a) y:=(slope v a hh).continuousAt
    have hg:=calm v a hh
    apply ContinuousAt.continuousWithinAt
    have hq:=v.good.positive
    unfold error recoil QV;fun_prop (disch:=positivity)
  obtain ⟨M,hM⟩:=isCompact_Icc.bddBelow_image he
  refine ⟨min M 0,fun y=>?_⟩
  by_cases e:y∈Larch.Dent.arc a
  · exact (min_le_left ..).trans (hM ⟨_,e,rfl⟩)
  simp [error,recoil,(quiet v ha e).1,(quiet v ha e).2]
def Covers (p:Params) (a s:ℝ):=∀v:Flight p,∀y,0<y→s^2≤(y-a)^2+s*amount v a y
theorem universal (h:Area p) (hq:0<p.q) (hc:p.C<0):
    ∃s>0,∀ᶠz in 𝓝 (code p),Area (form z)→Covers (form z) p.A s:=by
  obtain ⟨b,hb,hS⟩:=Rowan.bound h hq hc
  obtain ⟨s,hs,hg⟩:=bulge (show 1<p.A by linarith only [h.large]) b
  have hA:Continuous (fun z:Patch=>(form z).A):=by simp only [Basin.form];fun_prop
  have hQ:Continuous (fun z:Patch=>(form z).q):=by simp only [Basin.form];fun_prop
  refine ⟨s,hs,?_⟩
  filter_upwards [hS,hQ.continuousAt.eventually_const_lt hq,hA.continuousAt.eventually_lt_const (lt_add_of_pos_left p.A zero_lt_one)]
    with z hz hq ha hp v y hy
  exact (hg y hy).trans (add_le_add_right (mul_le_mul_of_nonneg_left (pays hp hq h.pos ha.le hb hy (hz v y hy)) hs.le) _)
theorem bright {s:ℝ} (v:Flight p) (hh:Covers p a s) (ha:0<a) (hr:r<s^2):
    ∀ᶠt in 𝓝[>] (0:ℝ),∀y,0<y→0<(cushion v ha).load (push p a r (-t)) (t*s) y:=by
  obtain ⟨M,hM⟩:=limit v ha
  let F:=fun t=>s^2-r+t*s^2*M
  have hc:Continuous F:=by unfold F;fun_prop
  have h₀:0<F 0:=by simpa [F] using hr
  filter_upwards [(hc.continuousAt.eventually_const_lt h₀).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hh' y hy
  rw [load v ha hy];refine mul_pos hh' ?_
  unfold F at ht
  linarith only [ht,hh v y hy,mul_le_mul_of_nonneg_left (hM y) (mul_nonneg hh'.le (sq_nonneg s))]
end Chambers.Skies.Median.Haven.Poplar