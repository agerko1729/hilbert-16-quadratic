import DuplexGuide261

/-! Every paired sink reaches arbitrarily close to the
unique weak wall on its straight intercept path. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Two (model σ Bay spec)
variable {p : Params} {b : FourCycles.Positive.Profile} {t : ℝ}

theorem Route.persistence (h : Route p b) (hv : Alive (go p t)) :
    ∀ᶠ s in 𝓝 t,s∈Ico 0 1 → Alive (go p s) := by
  obtain ⟨m,hm,⟨v⟩⟩ := hv
  obtain ⟨g⟩ := guide h.bay hm.zero hm.high hm.det
  have hc := ((smooth p).continuousAt.prodMk g.smooth.continuousAt).tendsto
  rw [g.anchor] at hc
  filter_upwards [hc.eventually (Affine.nest_lower (v.valid hm) m),g.zeros] with s hs hr ht
  obtain ⟨n,hn⟩ := h.strong ht
  have ha := hs ((Ascend.evalu _ _).symm.trans hr.1)
  change ((field (model (go p t))).nest m).encard≤((field (model (go p s))).nest (g.a s)).encard at ha
  rw [spec,spec,hn.only _ hr.1 hr.2] at ha
  exact ⟨_,hn,pair hn.zero hn.high ((v.count hm.trace.ne).trans ha)⟩

theorem Route.closed (h : Route p b) (ht : t∈Ico 0 1) (he : t∈closure {s | s<t ∧ Alive (go p s)}) :
    Alive (go p t) := by
  by_contra hn
  obtain ⟨m,hm⟩ := h.strong ht
  obtain ⟨n,hp,_⟩ := hm.ends
  obtain ⟨g⟩ := guide h.bay hm.zero hm.high hm.det
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp he
  choose a ha hv using fun i => (hu i).2
  let v := fun i => (hv i).some
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hk : Tendsto u (l:Filter ℕ) (𝓝 t) := hu'.mono_left (Ultrafilter.of_le _)
  have hh := (g.near hk ha).2
  have hF := ((smooth p).tendsto t).comp hk
  obtain ⟨r,hr,hR|hR⟩ := cross_limit hp hF hh (fun i => (v i).left)
  · exact hm.trace.ne hR.2
  obtain ⟨s,hs,hS|hS⟩ := cross_limit hp hF hh (fun i => (v i).right)
  · exact hm.trace.ne hS.2
  have h₁ := fun x hx => impossible hm hn x r hx hR
  rw [h₁ _ hS] at hs
  have hd := h.toStraightRise.alpha ht.2
  have hz : (go p t).R (go p t).A≤0 := (neg_pos.mp ((div_pos_iff_of_pos_right (add_pos zero_lt_one h.bay.A)).mp hd)).le
  exact g.no_collapse h.bay h.front ⟨hR,hm.sole hn hR hz⟩ (nonpositive hR hm.trace h₁) h₁ hk
    (fun i => (hu i).1) ha v hr hs

theorem Route.all (h : Route p b) (hv : Alive p) (ht : t∈Ico 0 1) : Alive (go p t) := by
  by_contra hn
  let S := {s∈Icc 0 t | ¬Alive (go p s)}
  have hi : IsClosed S := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro s hs
    by_cases hx : s∈Icc 0 t
    · have ha : Alive (go p s) := by by_contra he;exact hs ⟨hx,he⟩
      filter_upwards [h.persistence ha] with u hu hh
      exact hh.2 (hu ⟨hh.1.1,hh.1.2.trans_lt ht.2⟩)
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with u hu hh
    exact hu hh.1
  obtain ⟨s,hs,hl⟩ := (isCompact_Icc.of_isClosed_subset hi (fun _ hh => hh.1)).exists_isMinOn
    ⟨t,right_mem_Icc.mpr ht.1,hn⟩ continuous_id.continuousOn
  have h₀ := hs.1.1.lt_of_ne (fun he => hs.2 (by rw [←he,starts];exact hv))
  have hc : Ioo 0 s⊆{u | u<s ∧ Alive (go p u)} := by
    intro u hu
    refine ⟨hu.2,?_⟩
    by_contra he
    exact hu.2.not_ge (hl ⟨⟨hu.1.le,hu.2.le.trans hs.1.2⟩,he⟩)
  apply hs.2
  apply h.closed ⟨hs.1.1,hs.1.2.trans_lt ht.2⟩
  apply closure_mono hc
  rw [closure_Ioo h₀.ne];exact right_mem_Icc.mpr h₀.le

theorem Alive.route (hv : Alive p) : ∃b,Route p b := Port.route hv.choose_spec.1 hv.choose_spec.2.some
theorem Alive.goes (hv : Alive p) (ht : t∈Ico 0 1) : Alive (go p t) := hv.route.choose_spec.all hv ht
theorem Alive.lift (hv : Alive p) (ht : t∈Ico 0 1) : JoinedIn U (model p) (model (go p t)) := by
  have he := Two.Crest.line (smooth p) (a:=0) (b:=t) (by
    rw [uIcc_of_le ht.1];exact fun x hx => (hv.goes ⟨hx.1,hx.2.trans_lt ht.2⟩).valid)
  simpa only [starts] using he
end Chambers.Fence.Port