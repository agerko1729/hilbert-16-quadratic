import HoldGate261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p q : Plane} {t : ℝ}
    (r : Rail g) (h : Guard g K)
    (hs : ∀ p ∈ rim K, vel g p = 0 → det g p < 0)
include r h hs

theorem flexible (shift : ∀ p ∈ closure (inner K), ∃ t:ℝ,0<t ∧ vel g p = vel f p + (0,t*p.2)) : PartialTurn f g K := by
  intro p hp
  obtain ⟨t,ht,he⟩:=shift _ hp
  have hl : 0 ≤ r.L p := by
    rcases h.closure_cases hp with hp|hp
    · exact (r.positive h hs hp).le
    exact r.nonneg h hs hp
  have hu : vel f p = vel g p - (0,t*p.2) := eq_sub_of_add_eq he.symm
  have hv : wedge (vel g p) (vel f p) = t*r.c*p.2^2*r.L p := by
    rw [hu]; simp [wedge,r.field,L,S]; ring
  rw [hv]
  exact mul_nonneg (mul_nonneg (mul_nonneg ht.le r.scale.le) (sq_nonneg _)) hl

theorem excluded_zero (shift : ∀ p ∈ closure (inner K), ∃ t:ℝ,0<t ∧ vel g p = vel f p + (0,t*p.2))
    (hy : ∀ p : Plane, vel g p = 0 → p.2 = 0 → 0 ≤ det g p)
    (hp : p ∈ closure (inner K)) (hv : vel f p = 0) : p = 0 := by
  obtain ⟨t,ht,he⟩:=shift _ hp
  by_contra hne
  have hz : vel g p = (0,t*p.2) := by rw [he,hv,zero_add]
  have hm : vel g p ≠ 0 := by
    intro hh
    rcases h.closure_cases hp with hp|hp
    · exact spin_move (h.positive hp hne) hh
    have hx : t*p.2 = 0 := congrArg Prod.snd (hz.symm.trans hh)
    exact (hs _ hp hh).not_ge (hy _ hh ((mul_eq_zero.mp hx).resolve_left ht.ne'))
  have hx : p.2 ≠ 0 := by intro he; apply hm; simp [hz,he]
  have hg := congrArg Prod.fst hz
  rw [r.field] at hg
  have he : r.L p = 0 :=
    (mul_eq_zero.mp hg).resolve_left (mul_ne_zero (neg_ne_zero.mpr r.scale.ne') hx)
  rcases h.closure_cases hp with hp|hp
  · exact (r.positive h hs hp).ne' he
  exact hm (r.contact h hs hp he)

theorem draws_flexible (shift : ∀ p ∈ closure (inner K), ∃ t:ℝ,0<t ∧ vel g p = vel f p + (0,t*p.2))
    (he:0<tr g 0) (hz:vel f 0=0) (hd:0<det f 0) (ht:0<tr f 0) (hf:(zeros f).Finite)
    (hg:(zeros g).Finite) (hy:∀p,vel g p=0 → p.2=0 → 0≤det g p):Tests.At f 0:=by
  have hu:=r.flexible h hs shift
  have ha:=inward_rotor h.toRotor he hz hd ht
    (Filter.Eventually.mono ((inner_open h.finiteSize.isClosed).mem_nhds h.origin) (fun _ hp => hu _ (subset_closure hp)))
  obtain ⟨z,hz',hw,_⟩:=h.winds_within ha ⟨hz,hd,ht⟩ hu hg
  have hh (p:Plane) (hp:p∈closure (inner K)) (hv:vel f p=0):=r.excluded_zero h hs shift hy hp hv
  obtain ⟨G,hG,hp⟩:=hz'.loop hf (fun _ hp hv => hz'.outside (hh _ (hw hp) hv ▸ hp))
  exact ⟨hz,hd,.inr ⟨G,hG,h.center (hp.trans hw) hG (fun _ hp=>hh _ (subset_closure hp))⟩⟩
end Chambers.Wheel.Rail
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a:Pair} {K:Set Plane} {t:ℝ}
def bud (a:Pair) (t:ℝ) := {a with β:=a.β+t,c:=a.c-t*a.μ}
theorem bud0 (a:Pair):a.bud 0=a:=by simp [bud]
def petal (a:Pair) (t:ℝ):=(a.bud t).form (-(a.bud t).β)
theorem petal0 (a:Pair):a.petal 0=a.form (-a.β):=by rw [petal,bud0]
theorem petal_cont (a:Pair):Continuous a.petal:=by
  apply continuous_pi;intro i;fin_cases i <;>simp [petal,bud,form] <;>fun_prop
theorem RailData.buds (h:a.RailData):∀ᶠ t in 𝓝 (0:ℝ),(a.bud t).RailData:=by
  have hv:Continuous (fun t:ℝ=>Chambers.delta (a.petal t)):=by
    have:=a.petal_cont; unfold Chambers.delta Binary.delta;fun_prop
  have he:Chambers.delta (a.petal 0)≠0:=by rw [petal0,a.delta_eq 0 _];exact h.delta
  filter_upwards [hv.continuousAt.eventually_ne he] with t ht
  exact ⟨h.good,h.skew,by rw [show (a.bud t).cross=a.cross by simp [Pair.cross,bud];ring];exact h.cross,
    ((a.bud t).delta_eq (-(a.bud t).β) 0).trans_ne ht⟩
private theorem hi : (-1:ℝ)^2=1:=by norm_num
theorem RailData.petal (h:a.RailData) (hb:(a.bud t).RailData) (ht:0<t) (ha:a.β+t<0)
    (hg:Guard (a.atMark (-1) (-a.β)) K)
    (hk:∀ p∈rim K,vel (a.atMark (-1) (-a.β)) p=0 → det (a.atMark (-1) (-a.β)) p<0) :
    Tests.At (a.petal t) (-1,0):=by
  let b:=a.bud t
  let g:=b.atMark (-1) (-b.β)
  let z:=a.rail h.good h.skew hi (-a.β)
  have hz:vel g 0=0:=by unfold g;rw [b.spec hi];simp
  have hd:0<det g 0:=mark_index hb.good hi _
  have he:0<tr (a.atMark (-1) (-a.β)) 0:=by rw [mark_trace hi,a.rate];linarith only [ha,ht]
  have hf:0<tr g 0:=by unfold g;rw [mark_trace hi,b.rate];change 0< -(a.β+t)+(a.β+t)*(-1);linarith only [ha]
  have hp:Tests.At g 0:=by
    apply z.draws_flexible hg hk _ he hz hd hf (hb.mark_finite hi _) (h.mark_finite hi _) (a.good_axis h.good hi _)
    intro p hp
    have hl:0≤z.L p:=by
      rcases hg.closure_cases hp with hp|hp
      · exact (z.positive hg hk hp).le
      exact z.nonneg hg hk hp
    have hh:0<1-a.ρ:=by nlinarith only [h.good.2.2]
    refine ⟨t*(z.L p+1-a.ρ),mul_pos ht (by linarith only [hl,hh]),?_⟩
    unfold g
    rw [a.spec hi,b.spec hi]
    ext <;>simp [b,bud,z,rail,Rail.L,Rail.S];ring
  have hm:=hp.push (b.frame hi (-b.β)).inverse
  rw [←base hi,act_add,inv_act _ _ (b.frame hi (-b.β)).nonsingular] at hm
  simpa [Pair.petal,b] using hm
end Chambers.Twin.Pair