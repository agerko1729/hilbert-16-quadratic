import NoDown261
import Clock261

/-! A simple position-velocity curve with only ordinary turns
that enters the half-line from zero and exits at infinity
is strictly increasing. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Escape
variable {y v : ℝ → ℝ} {r : ℝ}

theorem tail (h : StrictMonoOn y (Ici r)) (hu : Continuous y) (hl : Tendsto y atTop atTop) :
    ∃ T : ℝ → ℝ, Continuous T ∧ T (y r)=r ∧ ∀ x, y r≤x → r≤T x ∧ y (T x)=x := by
  let f := fun t => if t<r then y r+t-r else y t
  have he (t) (ht : r≤t) : f t=y t := ite_eq_right ht.not_gt
  have hm : StrictMono f := by
    intro a b hab
    rcases lt_or_ge a r with ha|ha
    · rw [show f a=y r+a-r from ite_eq_left ha]
      rcases lt_or_ge b r with hb|hb
      · rw [show f b=y r+b-r from ite_eq_left hb]; linarith
      rw [he _ hb];linarith only [ha,h.monotoneOn (show r≤r from le_rfl) hb hb]
    rw [he _ ha,he _ (ha.trans hab.le)]
    exact h ha (ha.trans hab.le) hab
  have hs : Surjective f := by
    intro t
    rcases lt_or_ge t (y r) with ht|ht
    · refine ⟨t+r-y r,?_⟩
      unfold f;rw [ite_eq_left (by linarith)];ring
    obtain ⟨x,hx,hv⟩ := ((eventually_ge_atTop r).and (hl.eventually (eventually_ge_atTop t))).exists
    obtain ⟨b,hb,hh⟩ := intermediate_value_Icc hx hu.continuousOn ⟨ht,hv⟩
    exact ⟨b,(he _ hb.1).trans hh⟩
  let e := StrictMono.orderIsoOfSurjective f hm hs
  have hr : e r=y r := he _ le_rfl
  refine ⟨e.symm,e.symm.continuous,by rw [←hr,e.symm_apply_apply],fun x hx => ?_⟩
  have hh : r≤e.symm x := by rw [←e.le_iff_le,hr,e.apply_symm_apply];exact hx
  exact ⟨hh,(he _ hh).symm.trans (e.apply_symm_apply x)⟩

theorem last {a b k : ℝ} (hc : Continuous y) (h : a<b) (ha : y a≤k) (hb : k<y b) :
    ∃ t<b, y t=k ∧ (∀ s∈Ioc t b, k<y s) := by
  obtain ⟨t,⟨ht,he⟩,hh⟩ := (isCompact_Icc.inter_right (isClosed_le hc continuous_const)).exists_isGreatest
    (show (Icc a b ∩ {t|y t≤k}).Nonempty from ⟨a,⟨le_rfl,h.le⟩,ha⟩)
  have hl : t<b := ht.2.lt_of_ne (fun e => hb.not_ge (e ▸ he))
  have hk (s) (hs : s∈Ioc t b) : k<y s := lt_of_not_ge fun hn =>
    hs.1.not_ge (hh ⟨⟨ht.1.trans hs.1.le,hs.2⟩,hn⟩)
  have hv : ∀ᶠ s in 𝓝[>] t, k≤y s := (show ∀ᶠ s in 𝓝[>] t,s∈Ioo t b from Ioo_mem_nhdsGT hl).mono
    (fun _ hs => (hk _ ⟨hs.1,hs.2.le⟩).le)
  exact ⟨t,hl,le_antisymm he (ge_of_tendsto (hc.continuousAt.continuousWithinAt.tendsto) hv),hk⟩

theorem increasing (hy : Differentiable ℝ y) (hv : Differentiable ℝ v)
    (hp : ∀ t, 0<y t) (ha : Tendsto y atBot (𝓝 0)) (hb : Tendsto y atTop atTop)
    (hfinal : ∀ᶠ t in atTop, 0<v t)
    (hup : ∀ t, 0<v t → 0<deriv y t) (hdown : ∀ t, v t<0 → deriv y t<0)
    (hturn : ∀ t, v t=0 → deriv v t≠0) (hi : Injective (fun t => (y t,v t))) :
    ∀ t, 0<v t := by
  intro t
  by_contra! he
  obtain ⟨b,hb'⟩ := eventually_atTop.mp (hfinal.and (eventually_gt_atTop t))
  obtain ⟨r,hr,hz,hpos⟩ := last hv.continuous (hb' _ le_rfl).2 he (hb' _ le_rfl).1
  have hl (s) (hs : r<s) : 0<v s := by
    rcases le_total s b with hh|hh
    · exact hpos _ ⟨hs,hh⟩
    exact (hb' _ hh).1
  have hm : StrictMonoOn y (Ici r) := strictMonoOn_of_deriv_pos (convex_Ici _)
    hy.continuous.continuousOn (by rw [interior_Ici];exact fun x hx => hup _ (hl _ hx))
  obtain ⟨T,hT,h₀,hg⟩ := tail hm hy.continuous hb
  have hk : 0<deriv v r := by
    rcases lt_or_gt_of_ne (hturn _ hz) with hn|hn
    · have hd := (hv r).hasDerivAt.neg
      obtain ⟨s,hs,hs'⟩ := ((rising_sign (u:= -v) (by rw [hd.deriv];linarith) (by simp [hz])).1.and
        (show ∀ᶠ s in 𝓝[>] r,r<s from self_mem_nhdsWithin)).exists
      exact ((hl _ hs').not_gt (neg_pos.mp hs)).elim
    exact hn
  obtain ⟨q,hq,hv'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (rising_sign hk hz).2
  have hu : StrictAntiOn y (Icc q r) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hy.continuous.continuousOn (by rw [interior_Icc];exact fun x hx => hdown _ (hv' hx))
  obtain ⟨s,hs,hs'⟩ := exists_between (show q<r from hq)
  have hh := hu ⟨hs.le,hs'.le⟩ ⟨le_trans hs.le hs'.le,le_rfl⟩ hs'
  obtain ⟨a,h₁,h₂⟩ := ((eventually_lt_atBot s).and (ha.eventually (gt_mem_nhds (hp r)))).exists
  obtain ⟨x,hx,hxy,hx'⟩ := last hy.continuous h₁ h₂.le hh
  have hvs : 0≤v x := by
    by_contra! hn
    have hd := (hy x).hasDerivAt.const_sub (y r)
    obtain ⟨w,hw,hw'⟩ := ((rising_sign (u:= fun t => y r-y t) (by rw [hd.deriv];linarith [hdown _ hn])
      (by rw [hxy,sub_self])).1.and (show ∀ᶠ w in 𝓝[>] x,w∈Ioo x s from Ioo_mem_nhdsGT hx)).exists
    exact (hx' _ ⟨hw'.1,hw'.2.le⟩).not_gt (sub_pos.mp hw)
  let D := fun t => v t-v (T (y t))
  have hc : Continuous D := hv.continuous.sub (hv.continuous.comp (hT.comp hy.continuous))
  have hxD : 0≤D x := by unfold D;rw [hxy,h₀,hz,sub_zero];exact hvs
  have hsD : D s≤0 := by
    have hv₀ : 0≤v (T (y s)) := by
      rcases eq_or_lt_of_le (hg _ hh.le).1 with hv|hv
      · rw [←hv,hz]
      exact (hl _ hv).le
    exact sub_nonpos.mpr ((show v s<0 from hv' ⟨hs,hs'⟩).le.trans hv₀)
  obtain ⟨u,hu,hd⟩ := intermediate_value_Icc' hx.le hc.continuousOn ⟨hsD,hxD⟩
  have hu' : y r≤y u := by
    rcases eq_or_lt_of_le hu.1 with rfl|hu'
    · exact hxy.ge
    exact (hx' _ ⟨hu',hu.2⟩).le
  obtain ⟨he,hf⟩ := hg _ hu'
  have hh : u=T (y u) := hi (Prod.ext hf.symm (sub_eq_zero.mp hd))
  exact (hu.2.trans_lt hs').not_ge (he.trans_eq hh.symm)
end Chambers.Wheel.Escape
