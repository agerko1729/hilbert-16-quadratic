import CrowdRail261
/-! The first-return continuation on the open secant,
following SecPegReturn261, SecStrike261, SecRecover261
and SecBridge261. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.CrowdPair.Route

open Wheel Chambers.Affine
open FourCycles (Loop ReturnAt)
variable {L : Route} {t x : ℝ} {K : Set Plane}
abbrev ray := FourCycles.Rotation.ray
def hit (L : Route) (t x y : ℝ) := (field (L.F t)).FirstHit ray (peg x) (peg y)

theorem vertical (ht : t∈L.interval) (hx : x∈Ioo (0:ℝ) 1) :
    0<((field (L.F t)).eval (peg x)).2 := by
  have hs := L.speed ht hx
  simp [spin,peg,wedge] at hs
  rw [field_eval]
  exact pos_of_mul_pos_right hs hx.1.le

theorem Crossing.hit (h : L.Crossing t x K) : L.hit t x x := by
  have hp := h.rim.1
  obtain ⟨w,hw,⟨a,b,hab⟩,⟨T,hT,ht⟩,he⟩ := h.periodic
  rw [←he] at hp
  obtain ⟨s,hs⟩ := hp
  let z := fun t => w (t+s)
  have h₀ : z 0=peg x := by simpa [z] using hs
  have hz : (field (L.F t)).Solution z := by
    intro t
    have hh := (hw (t+s)).scomp t ((hasDerivAt_id' t).add_const s)
    rw [one_smul] at hh;exact hh
  have hper : Periodic z T := by intro u;simpa only [z,add_right_comm] using ht (u+s)
  have hm : z (a-s)≠z (b-s) := by simpa [z] using hab
  let A : Loop (field (L.F t)) := ⟨z,hz,⟨_,_,hm⟩,T,hT,hper⟩
  obtain ⟨P,hP,hz',hno⟩ := FourCycles.Retention.first_period A
  have h₁ : z P=peg x := by simpa [h₀] using (show z (0+P)=z 0 from hz' 0)
  refine ⟨P,hP,z,h₀,h₁,fun u _ => hz u,?_⟩
  intro u hu hr
  have hi : z u∈K := by rw [←he];exact mem_range_self _
  have hk : peg (z u).1=z u := Prod.ext rfl hr.2.symm
  have hj := peg_unique hr.1 h.positive (hk.symm ▸ h.guard.orbit_rim h.periodic hi) h.rim
  apply hno u hu
  change z u=z 0
  rw [h₀,←hj,hk]

theorem hit.cross (ht : t∈L.interval) (hx : x∈Ioo (0:ℝ) 1) (h : L.hit t x x) : ∃ K, L.Crossing t x K := by
  obtain ⟨T,hT,z,h₀,h₁,hd,hno⟩ := h
  obtain ⟨u,hu,hper,he,_⟩ := FourCycles.Field.extend_closed hT (h₁.trans h₀.symm) hd
  have hu' : u 0=peg x := (he ⟨le_rfl,hT.le⟩).trans h₀
  have hm : u (T/2)≠u 0 := by
    rw [he (show T/2∈Icc 0 T by constructor <;> linarith),hu']
    intro e
    apply hno (T/2) ⟨by linarith,by linarith⟩
    rw [e];exact ⟨hx.1,rfl⟩
  have hG : (field (L.F t)).PeriodicOrbit (range u) := ⟨u,hu,⟨_,_,hm⟩,⟨T,hT,hper⟩,rfl⟩
  have hv := peg_marks (L.rotor _ ht) (L.focus _ ht) (L.saddle _ ht) (L.index _ ht) hx hG ⟨0,hu'⟩
  exact ⟨_,ht,hx.1,hG,hv,(L.guard ht hG hv).orbit_rim hG ⟨0,hu'⟩⟩

theorem Crossing.local_return (h : L.Crossing t x K) :
    ∃ P : ℝ × ℝ → ℝ, ReturnAt (field (L.F t)) K (fun y => P (t,y)) x ∧
      ∀ᶠ w in 𝓝 (t,x), ContinuousAt P w ∧ 0<P w ∧ L.hit w.1 w.2 (P w) := by
  obtain ⟨T,hT,z,h₀,h₁,hz,hi⟩ := h.hit
  have hn := (vertical h.ht ⟨h.positive,h.below⟩).ne'
  obtain ⟨H⟩ := FourCycles.Rotation.ray_section_flow hT h.positive h.positive
    ((field_eval _ _).trans (L.rotor _ h.ht).base) h₀ h₁ hz hi hn hn
  let d : ℝ × ℝ → FourCycles.Flow.Data := fun w => (FourCycles.Flow.coefficients (field (L.F w.1)),peg w.2)
  let Q := fun p => H.flow (p,H.time p)
  let P := fun w => (Q (d w)).1
  have he : d (t,x)=(FourCycles.Flow.coefficients (field (L.F t)),z 0) := by rw [h₀]
  have hd : Continuous d := (physical_params.comp (L.cont.comp continuous_fst)).prodMk
    (continuous_snd.prodMk continuous_const)
  have hQ : AnalyticAt ℝ Q (d (t,x)) := by rw [he];exact H.analytic_end
  have hc : ContDiffAt ℝ 3 (fun y => P (t,y)) x := by
    have hv : ContDiffAt ℝ 3 (fun y => d (t,y)) x := by dsimp [d,peg];fun_prop
    exact ((hQ.contDiffAt.comp x hv).fst)
  have hw : ∀ᶠ w in 𝓝 (t,x), ContinuousAt P w ∧ 0<P w ∧ L.hit w.1 w.2 (P w) := by
    have hf := H.first
    rw [←he] at hf
    have hm := continuousAt_snd.eventually_const_lt (show 0<(t,x).2 from h.positive)
    filter_upwards [(hd.tendsto _).eventually hf,(hd.tendsto _).eventually hQ.eventually_analyticAt,hm]
      with w hhit hc hm
    obtain ⟨hh,hs⟩ := hhit ⟨hm,rfl⟩
    have hpeg : Q (d w)=peg (P w) := Prod.ext rfl hh.2
    change (FourCycles.Flow.field (FourCycles.Flow.coefficients (field (L.F w.1)))).FirstHit ray
      (peg w.2) (Q (d w)) at hs
    rw [FourCycles.Flow.field_coefficients,hpeg] at hs
    exact ⟨(hc.continuousAt.comp hd.continuousAt).fst,hh.1,hs⟩
  have hP : P (t,x)=x := by
    unfold P Q
    rw [he,H.time_eq,H.agrees _ ⟨hT.le,le_rfl⟩,h₁];rfl
  refine ⟨P,⟨h.periodic,hP,hc,peg,0,1,⟨h.positive,h.below⟩,h.rim.1,by unfold peg;fun_prop,
    fun _ _ _ _ e => congrArg Prod.fst e,?_,?_⟩,hw⟩
  · have hd : deriv peg x=(1,0) := ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0:ℝ))).deriv
    rw [hd]
    simpa [FourCycles.wedge] using hn
  have ht : Tendsto (fun y : ℝ => (t,y)) (𝓝 x) (𝓝 (t,x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hw,hc.continuousAt.eventually_lt_const (hP.trans_lt h.below)] with y hy hy'
  obtain ⟨T,hT,v,h₀,h₁,hv,hn⟩ := hy.2.2
  refine ⟨⟨hy.2.1,hy'⟩,T,hT,v,h₀,h₁,hv,?_⟩
  rintro u hu ⟨r,hr,he⟩;exact hn u hu (he ▸ (show peg r∈ray from ⟨hr.1,rfl⟩))


open Chambers.Affine Wheel
variable {L : Route} {t s x y : ℝ} {K : Set Plane}

theorem Crossing.left (h : L.Crossing t x K) (hs : s∈L.interval) (hlo : s<t) (he : L.hit s x y) :
    y<x := by
  obtain ⟨T,hT,z,h₀,h₁,hd,_⟩ := he
  have h₃ := (L.turn _ hs _ h.ht hlo).enters h.regular
  have hi : peg y∈inner K := by
    rw [←h₁]
    apply h.guard.arc_enter hT (v:=fun u => (field (L.F s)).eval (z u)) hd
    · intro u _ hu;rw [field_eval];exact h₃ _ hu
    rw [h₀];exact Guard.rim_closure h.rim
  apply (div_lt_one h.positive).mp
  apply inner_lt h.rim.1
  rwa [peg_scale,div_mul_cancel₀ _ h.positive.ne']

theorem Crossing.right (h : L.Crossing t x K) (hs : s∈L.interval) (hhi : t<s)
    (he : L.hit s x y) (hy : 0<y) : x<y := by
  by_contra! hn
  have ha : peg y∈closure (inner K) := by
    rcases hn.eq_or_lt with rfl|hn
    · exact Guard.rim_closure h.rim
    exact subset_closure (peg_lt h.rim hy hn)
  obtain ⟨T,hT,z,h₀,h₁,hd,_⟩ := he
  let w := fun u => z (T-u)
  have h' : ∀ u∈Icc 0 T, HasDerivAt w (-vel (L.F s) (w u)) u := by
    intro u hu
    have he := (hd (T-u) ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩).scomp u ((hasDerivAt_id' u).const_sub T)
    rw [neg_one_smul,field_eval] at he
    exact he
  have h₃ := (L.turn _ h.ht _ hs hhi).beyond h.regular
  have hp : w T∈inner K := by
    apply h.guard.arc_enter hT h'
    · intro u _ hu
      rw [show wedge (vel (L.F t) (w u)) (-vel (L.F s) (w u))=wedge (vel (L.F s) (w u)) (vel (L.F t) (w u)) by simp [wedge];ring]
      exact h₃ _ hu
    simpa [w,h₁] using ha
  simp only [w,sub_self,h₀] at hp
  exact inner_ne hp h.rim.1

theorem Crossing.lift (h : L.Crossing t x K) : ∃ z T, ClosedOrbit (L.F t) z T ∧
    range (affine ∘ z)=K ∧ z 0=Lift.up (peg x) := by
  obtain ⟨z,T,hz,hK⟩ := Lift.of_periodic h.periodic
  obtain ⟨u,hu⟩ := hK.symm.subset (mem_image_of_mem Lift.up h.rim.1)
  refine ⟨_,_,hz.shift u,?_,by simpa using hu⟩
  rw [←lift_eq hK]
  ext p
  constructor
  · rintro ⟨s,rfl⟩;exact mem_range_self (s+u)
  rintro ⟨s,rfl⟩
  exact ⟨s-u,by simp⟩


open Wheel
variable {L : Route} {t s x y : ℝ} {K H : Set Plane}

theorem Crossing.ordered (h : L.Crossing t x K) (k : L.Crossing s y H)
    (hn : ¬L.Works) (ht : t<s) : x≤y := by
  by_contra! hx
  obtain ⟨u,hu,hu'⟩ := exists_between ht
  exact hn ⟨u,_,_,_,_,_,_,h,k,hu,hu',hx⟩

private theorem Crossing.bridge (h : L.Crossing t x K) {P : ℝ × ℝ → ℝ}
    (hp : ∀ᶠ w in 𝓝 (t,x), ContinuousAt P w ∧ 0<P w ∧ L.hit w.1 w.2 (P w)) :
    ∀ᶠ y in 𝓝 x, ∃ v G, L.Crossing v y G ∧ (y<P (t,y) → v<t) := by
  obtain ⟨W,hW,V,hV,hWV⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hW (Ioo_mem_nhds h.ht.1 h.ht.2))
  obtain ⟨s,hs,hs'⟩ := exists_between hab.1
  obtain ⟨u,hu,hu'⟩ := exists_between hab.2
  have h₁ (v) (hv : v∈Icc s u) := hsub ⟨hs.trans_le hv.1,hv.2.trans_lt hu'⟩
  have h₂ (v y) (hv : v∈Icc s u) (hy : y∈V) :=
    hWV (show (v,y)∈W ×ˢ V from ⟨(h₁ v hv).1,hy⟩)
  have hvs : s∈Icc s u := ⟨le_rfl,(hs'.trans hu).le⟩
  have hvu : u∈Icc s u := ⟨hvs.2,le_rfl⟩
  have hsx := h₂ _ _ hvs (mem_of_mem_nhds hV)
  have hux := h₂ _ _ hvu (mem_of_mem_nhds hV)
  have hleft := h.left (h₁ s hvs).2 hs' hsx.2.2
  have hright := h.right (h₁ u hvu).2 hu hux.2.2 hux.2.1
  have css : ContinuousAt (fun y => P (s,y)) x :=
    hsx.1.comp (continuousAt_const.prodMk continuousAt_id)
  have cuu : ContinuousAt (fun y => P (u,y)) x :=
    hux.1.comp (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [hV,Ioo_mem_nhds h.positive h.below,
    css.eventually_lt continuousAt_id hleft,continuousAt_id.eventually_lt cuu hright] with y hy hyI hsy huy
  have claim (w : ℝ) (hw : w∈Icc s u) (hw' : y<P (w,y)) :
      ∃ v G, L.Crossing v y G ∧ v<w := by
    have c : ContinuousOn (fun v => P (v,y)) (Icc s w) := fun v hv =>
      ((h₂ _ _ ⟨hv.1,hv.2.trans hw.2⟩ hy).1.comp (f := fun v => (v,y))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hw.1 c ⟨hsy.le,hw'.le⟩
    change P (v,y)=y at he
    have hm : v∈Icc s u := ⟨hv.1,hv.2.trans hw.2⟩
    have hh : L.hit v y (P (v,y)) := (h₂ v y hm hy).2.2
    rw [he] at hh
    obtain ⟨G,hG⟩ := hit.cross (h₁ v hm).2 hyI hh
    exact ⟨v,G,hG,hv.2.lt_of_ne (by rintro rfl;exact hw'.ne' he)⟩
  by_cases hr : y<P (t,y)
  · obtain ⟨v,G,hG,hv⟩ := claim t ⟨hs'.le,hu.le⟩ hr
    exact ⟨v,G,hG,fun _ => hv⟩
  obtain ⟨v,G,hG,_⟩ := claim u hvu huy
  exact ⟨v,G,hG,fun h => (hr h).elim⟩

theorem Crossing.extend (h : L.Crossing t x K) (hn : ¬L.Works) :
    (∃ v y G, L.Crossing v y G ∧ t≤v ∧ x<y) ∧ Limit.pointed (L.F t) (Lift.up (peg x)) := by
  obtain ⟨P,hP,hnear⟩ := h.local_return
  have hi : ∀ᶠ y in 𝓝[>] x, (∃ v G, L.Crossing v y G ∧ t≤v ∧ x<y) ∧ P (t,y)≤y := by
    filter_upwards [(h.bridge hnear).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
    obtain ⟨v,G,k,hk⟩ := hy
    have ht : t≤v := le_of_not_gt fun hm => (k.ordered h hn hm).not_gt hy'
    exact ⟨⟨v,G,k,ht,hy'⟩,le_of_not_gt fun hr => ht.not_gt (hk hr)⟩
  constructor
  · obtain ⟨y,⟨v,G,hv⟩,_⟩ := hi.exists
    exact ⟨v,y,G,hv⟩
  obtain ⟨z,T,hz,hK,hp⟩ := h.lift
  refine ⟨z,T,hz,?_,hp⟩
  have he := Return.multiplier hz (hK.symm ▸ hP)
  rw [←he]
  by_contra! hd
  obtain ⟨_,hfix,hc,_⟩ := hP
  have hm := ((hc.differentiableAt (by norm_num)).hasDerivAt.sub (hasDerivAt_id' x)).deriv
  have hh : 0<deriv (fun y => P (t,y)-y) x := hm.symm ▸ sub_pos.mpr hd
  obtain ⟨y,hy,hinc⟩ := (hi.and (rising_sign hh (sub_eq_zero.mpr hfix)).1).exists
  exact hy.2.not_gt (sub_pos.mp hinc)

end Chambers.CrowdPair.Route
