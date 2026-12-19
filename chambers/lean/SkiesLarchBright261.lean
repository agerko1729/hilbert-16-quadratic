import SkiesLarchSwell261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

namespace Dent
open Bautin.Sky (Flight Lee)
open Bautin.Sky.Pull (Rm RV QV recoil)
open Dune.Course (Lift signal)
variable {t:ℝ}
def step (p:Params) (t:ℝ):Params:={p with C:=p.C+t, e:=p.e-2*p.A*t,j:=p.j+p.A^2*t}
theorem run_eq (m:ℝ):Flight.run (step p t) m y=Flight.run p m y:=rfl
def D (u:Flight p) (ha:0<p.A) (x y:ℝ):=
  (swell u ha).act 0 y+x*recoil p 0 (cut p.A y) (lip p.A y) y
theorem load (u:Flight p) (ha:0<p.A) (hy:0<y):
    (swell u ha).load (step p t) x y=t*(y-p.A)^2+x*D u ha x y:=by
  let l:=swell u ha
  have he:l.load (step p t) x y=t*(y-p.A)^2+l.load p x y:=by
    unfold Lift.load;rw [run_eq]
    simp only [Bautin.Sky.res,Bautin.Sky.off,Bautin.Sky.dip,Bautin.Sky.g,Params.k,step]
    ring
  rw [he,l.press (d:=0) rfl rfl (by simp) hy]
  simp only [D,Prod.fst_zero,Prod.snd_zero]
  change _ + (_ + _ + _ + x^2*recoil p 0 (cut _ _) (lip _ _) _)=_
  unfold l;ring
theorem pos (u:Flight p) (ha:0<p.A):0<D u ha 0 p.A:=by
  have he:0<width p.A p.A:=by unfold width;simpa using sq_pos_of_pos (half_pos ha)
  have hf:lip p.A p.A<0:=by
    simp only [lip,max_eq_left he.le,sub_self,zero_pow (by decide:2≠0),mul_zero,zero_sub]
    exact mul_neg_of_pos_of_neg (mul_pos ha he) (neg_neg_of_pos he)
  simpa [D,Lift.act,signal,swell,cut,RV,QV] using mul_neg_of_neg_of_pos hf (u.run_pos ha)
theorem D_ct (u:Flight p) (ha:0<p.A) (hy:0<y):ContinuousAt (uncurry (D u ha)) (x,y):=by
  have ht:ContinuousAt (fun z:ℝ×ℝ=>u.tangent z.2) (x,y):=(u.tangent_rate hy).continuousAt.comp_of_eq (continuousAt_snd (p:=(x,y))) rfl
  have hr:ContinuousAt (fun z:ℝ×ℝ=>u.ratioTerm z.2) (x,y):=(u.ratioTerm_cont hy).comp_of_eq (continuousAt_snd (p:=(x,y))) rfl
  change ContinuousAt (fun z:ℝ×ℝ=>D u ha z.1 z.2) (x,y)
  simp only [D,Lift.act,signal,swell,RV,QV,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_mul,
    sub_zero,zero_div,zero_add,add_zero,Rm,Flight.run,recoil,cut,lip,cuff,width]
  fun_prop
theorem bright (u:Flight p) (ha:0<p.A) (ht:0<t):
    ∃x,∀y,0<y→0<(swell u ha).load (step p t) x y:=by
  let F:=fun z:ℝ×ℝ=>t*(z.2-p.A)^2+z.1*D u ha z.1 z.2
  have he:∀ᶠ x in 𝓝 (0:ℝ),∀y∈arc p.A,0<x→0<F (x,y):=by
    apply (show IsCompact (arc p.A) from isCompact_Icc).eventually_forall_of_forall_eventually
    intro y hy
    have hd:=D_ct (x:=0) u ha ((half_pos ha).trans_le hy.1)
    by_cases h:y=p.A
    · subst y
      filter_upwards [hd.eventually_const_lt (pos u ha)] with z hz hx
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le (sq_nonneg _)) (mul_pos hx hz)
    have hk:ContinuousAt F (0,y):=((continuousAt_const.mul ((continuousAt_snd.sub continuousAt_const).pow 2)).add (continuousAt_fst.mul hd))
    exact (hk.eventually_const_lt (show 0<F (0,y) by simpa [F] using mul_pos ht (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))).mono fun _ he _=>he
  obtain ⟨x,hx,hh⟩:=((show ∀ᶠx in 𝓝[>] (0:ℝ),0<x from self_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨x,fun y hy=>?_⟩
  rw [load u ha hy]
  by_cases h:y∈arc p.A
  · exact hh y h hx
  have hn:y≠p.A:=by intro e;apply h;rw [e];constructor <;>linarith
  obtain ⟨hf,hg⟩:=shut ha h
  simpa [D,Lift.act,signal,swell,hf,hg,recoil,RV,QV] using mul_pos ht (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
end Dent
end Chambers.Skies.Median.Haven.Larch