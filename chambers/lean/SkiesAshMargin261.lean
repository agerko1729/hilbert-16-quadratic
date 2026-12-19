import SkiesAshSlope261
import SkiesYewPressure261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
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
open Larch (Bank Proper Sap Grove)

namespace March
variable {a:ℝ}

open Bautin.Sky (Flight)
open Bautin.Sky.Pull (Rm RV QV recoil)
open Bautin.Sky.Press (V shape rock rim_bound rim_D stroke levy)
open Dune.Course (Lift signal)
open Larch.Dent (swell)

def size (y:ℝ):=1+y+y^2
theorem size_far (ha:1<a) (hy:0<y) (he:y∉Larch.Dent.arc a):size y≤32*(y-a)^2:=by
  unfold size
  rw [Larch.Dent.arc,mem_Icc,not_and_or,not_le,not_le] at he
  rcases he with he|he
  · nlinarith only [ha,hy,he,mul_self_le_mul_self hy.le (show y≤a-y by linarith),sq_nonneg (1-y)]
  nlinarith only [ha,hy,he,mul_self_le_mul_self hy.le (show y≤2*(y-a) by linarith),sq_nonneg (1-y)]
theorem bulge (u:Flight p) (h:Bank p) {e:ℝ} (he:0<e):
    ∃s>0,∀y,0<y→s^2*size y≤e*(y-p.A)^2+s*(swell u h.pos).act 0 y:=by
  let Z:=fun z:Plane=>Larch.Dent.D u h.pos 0 z.2-z.1*size z.2
  let F:=fun z:Plane=>e*(z.2-p.A)^2+z.1*Z z
  have hc:∀ᶠ x in 𝓝 (0:ℝ),∀y∈Larch.Dent.arc p.A,0<x→0<F (x,y):=by
    apply (show IsCompact (Larch.Dent.arc p.A) from isCompact_Icc).eventually_forall_of_forall_eventually
    intro y hy
    have hd:=Larch.Dent.D_ct (x:=0) u h.pos ((half_pos h.pos).trans_le hy.1)
    have hr:ContinuousAt Z (0,y):=by
      have hD:ContinuousAt (fun z:Plane=>Larch.Dent.D u h.pos 0 z.2) (0,y):=
        hd.comp (x:=(0,y)) (f:=fun z:Plane=>((0:ℝ),z.2)) (continuousAt_const.prodMk continuousAt_snd)
      unfold Z size;fun_prop
    by_cases hy:y=p.A
    · subst y
      have hp:0<Z (0,p.A):=by simpa [Z] using Larch.Dent.pos u h.pos
      filter_upwards [hr.eventually_const_lt hp] with z hz hx
      exact add_pos_of_nonneg_of_pos (mul_nonneg he.le (sq_nonneg _)) (mul_pos hx hz)
    have hk:ContinuousAt F (0,y):=((continuousAt_const.mul ((continuousAt_snd.sub continuousAt_const).pow 2)).add (continuousAt_fst.mul hr))
    exact (hk.eventually_const_lt (show 0<F (0,y) by simpa [F] using mul_pos he (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)))).mono fun _ he _=>he
  have hd:Continuous (fun x:ℝ=>32*x^2):=by fun_prop
  have hj:∀ᶠ x in 𝓝 (0:ℝ),32*x^2<e:=hd.continuousAt.eventually_lt_const (by simpa using he)
  obtain ⟨s,hs,hh,hg⟩:=((show ∀ᶠx in 𝓝[>] (0:ℝ),0<x from self_mem_nhdsWithin).and ((hc.and hj).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨s,hs,fun y hy=>?_⟩
  by_cases ht:y∈Larch.Dent.arc p.A
  · have hv:=hh y ht hs
    simp only [F,Z,Larch.Dent.D,zero_mul,add_zero] at hv
    linarith only [hv]
  obtain ⟨hf,hk⟩:=Larch.Dent.shut h.pos ht
  have hu:(swell u h.pos).act 0 y=0:=by simp [Lift.act,signal,swell,hf,hk,RV,QV]
  rw [hu,mul_zero,add_zero]
  linarith only [mul_le_mul_of_nonneg_left (size_far h.tall hy ht) (sq_nonneg s),
    mul_le_mul_of_nonneg_right hg.le (sq_nonneg (y-p.A))]
end March
end Chambers.Skies.Median.Haven.Ash