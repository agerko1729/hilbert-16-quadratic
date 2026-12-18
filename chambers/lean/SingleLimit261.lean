import SingleRing261
import SingleStrong261
import DuplexReduce261

/-! A single orbit with an empty sink shrinks at a clean ordinary
    Hopf wall. A hypothetical exterior orbit would produce an
    earlier pair and force the original orbit into the pair interval. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {e : ℝ}
abbrev mixed := TraceWall.locus 1 (-1)
def Pure (a : Pair) := a.RailData ∧ angularTag (a.form 0)=1 ∧ 0<a.β ∧ a.quantity<0 ∧
  Hopf.Clean (a.form (-a.β)) (1,0)

theorem Rider.pure (h : a.Rider e 1) (ha : angularTag (a.form 0)=1) (hb : |e|<a.β) : a.Pure := by
  have hv : 0<a.β := (abs_nonneg _).trans_lt hb
  have hn := h.negative ha hv
  have ht : tr (a.form (-a.β)) (1,0)=0 := by simp [rate]
  have hp : tr (a.form e) (-1,0)<0 := by rw [rate];linarith only [(abs_lt.mp hb).2]
  have hr : tr (a.form (-a.β)) (-1,0)<0 := by rw [rate];linarith only [hv]
  have hu := h.toRailData
  have hi := h.sign
  have ho := hu.sink (by norm_num : (-1:ℝ)^2=1) h.limit_lt h.regular hp h.vacant
  have hc := a.frame hi (-a.β)
  refine ⟨hu,ha,hv,hn,a.root hi,a.regular_axis hu.good hi,ht,hu.simple _,(hu.inf _).1,
    hu.ahead hi (h.safe h.limit_lt ht.ge) ho.safe,?_,?_⟩
  · intro z T hz
    have hG := hz.projects
    have hs := hu.located hi ho.none _ hG
    have hh := FourCycles.Conjugacy.surrounds_map hc.conjugacy.map hs
    change FourCycles.Surrounds _ (act (reflect 1) (1,0)+(-1,0)) at hh
    rw [base hi] at hh
    have he := hc.conjugacy.periodic hG
    apply h.no_ring ha hn _ hh
    rwa [turn,zero_sub]
  intro p hp hd he
  exact (hu.marks hp hd).resolve_right (fun hh => hr.ne (hh ▸ he))

theorem Pure.inside (h : a.Pure) : a.ride 1 (-a.β)∈mixed := by
  obtain ⟨hr,_,hv,hn,h⟩ := h
  apply hr.trace (by norm_num) h.trace.ge (by rw [rate];linarith only [hv]) (by norm_num)
  apply TraceWall.fair h.simple h.infinite (by rintro ⟨z,T,hz,_⟩;exact h.no_orbit _ _ hz) h.nocircuit
  intro p hp
  rw [h.only _ hp.1 hp.2.1 hp.2.2]
  exact hn.ne

theorem Rider.basic (h : a.Rider e 1) (he : a.Solid e 1)
    (hi : angularTag (a.form e)=1) (hb : |e|<a.β) :
    a.Pure ∧ JoinedIn mixed (a.ride 1 e) (a.ride 1 (-a.β)) := by
  have ha := h.pure ((a.angle_static 0 e).trans hi) hb
  exact ⟨ha,h.glides he h.limit_lt (by rw [a.rate];linarith only [(abs_lt.mp hb).2]) ha.inside⟩

end Chambers.Twin.Pair
namespace Chambers.Twin.Branch
open Chambers.Affine
variable {x : Row}

theorem simplex (hx : profile x=(1,2,1,1)) (hn : sizes x 0=(1,1)) :
    ∃ a : Pair,∃ e,a.Pure ∧ JoinedIn U (reflect x) (a.form e) ∧
      JoinedIn Pair.mixed (a.ride 1 e) (a.ride 1 (-a.β)) := by
  let f := reflect x
  have hf := (reflect_U _).mpr x.2.1
  have hr := SecWeak.rotor_flip x.2.2.2.1.1 x.2.2.2.2.1
  have he := (SecWeak.profile_flip _).trans hx
  have ht : 0<tr f 0 := by rw [←flipY_zero,reflect_tr,x.2.2.2.1.2];exact zero_lt_one
  have hN : sizes f 0=(1,1) := by rw [←flipY_zero,←sizes_reflect,hn]
  obtain ⟨a,e,h₁,h₂,h₃,hj⟩ := Adapt.mixed_generic hf hr ht he hN
  have htag := (tags_eq (mk_eq_of_joined hj.joined_subtype)).1.symm.trans (congrArg Prod.fst he)
  obtain ⟨hp,hw⟩ := h₁.basic (h₁.step h₂) htag h₃
  exact ⟨a,e,hp,hj,hw⟩
end Chambers.Twin.Branch