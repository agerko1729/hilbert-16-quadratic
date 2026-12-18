import AscendDuetCarry261

/-! The opposite orbit persists through the whole linear variation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight res)
variable {p r : Params} {m : Plane} {t : ℝ} {b : FourCycles.Positive.Profile}

theorem forever {a b : ℝ} {Q : ℝ → Prop} (ha : Q a)
    (hp : ∀t∈Icc a b,Q t → ∀ᶠs in 𝓝 t,s∈Icc a b → Q s)
    (hc : ∀t∈Ioc a b,(∀s∈Ico a t,Q s) → Q t) :
    ∀t∈Icc a b,Q t := by
  intro t ht
  by_contra hn
  let S := {s∈Icc a b | ¬Q s}
  have hi : IsClosed S := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro s hs
    by_cases hx : s∈Icc a b
    · have hq : Q s := by by_contra he;exact hs ⟨hx,he⟩
      filter_upwards [hp s hx hq] with u hu hh
      exact hh.2 (hu hh.1)
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with u hu hh
    exact hu hh.1
  obtain ⟨s,hs,hl⟩ := (isCompact_Icc.of_isClosed_subset hi (fun _ hh => hh.1)).exists_isMinOn
    ⟨t,ht,hn⟩ continuous_id.continuousOn
  have h₀ := hs.1.1.lt_of_ne (fun he => hs.2 (he ▸ ha))
  apply hs.2
  apply hc s ⟨h₀,hs.1.2⟩
  intro u hu
  by_contra he
  exact hu.2.not_ge (hl ⟨⟨hu.1,hu.2.le.trans hs.1.2⟩,he⟩)

theorem ascend_forever {P : ℝ → Params} {a b : ℝ}
    (hp : ∀t∈Icc a b,∃u m,Banks (P t) u m) (ha : Carry (P a))
    (hc : ∀t∈Icc a b,ContinuousAt (fun s=> model (P s).flipped) t)
    (he : ∀t∈Ioc a b,Nonempty (Flight (P t).flipped) →
      ∃s∈Ico a t,Nonempty (Bautin.Sky.Fence (P s).flipped)) :
    ∀t∈Icc a b,Carry (P t) := by
  apply forever (Q:=fun s=>Carry (P s)) ha
  · intro t ht hv
    obtain ⟨u,m,hu⟩ := hp t ht
    exact (hu.cold.keep hv (hc t ht)).mono (fun _ hi _=>hi)
  intro t ht hv
  have hg := Ioc_subset_Icc_self ht
  obtain ⟨u,m,hu⟩ := hp t hg
  have h₁ : t∈closure (Ioo a t) := by rw [closure_Ioo ht.1.ne];exact ⟨ht.1.le,le_rfl⟩
  obtain ⟨v,hv',hh⟩ := mem_closure_iff_seq_limit.mp h₁
  let l := Ultrafilter.of (atTop:Filter ℕ)
  have hk : Tendsto v (l:Filter ℕ) (𝓝 t) := hh.mono_left (Ultrafilter.of_le _)
  apply hu.land (P:=P ∘ v) ((hc t hg).tendsto.comp hk)
  · intro i
    obtain ⟨r,z,hr⟩ := hp _ ⟨(hv' i).1.le,(hv' i).2.le.trans ht.2⟩
    exact ⟨r,z,hr,hv _ (Ioo_subset_Ico_self (hv' i))⟩
  intro hf
  obtain ⟨s,hs,hf⟩ := he t ht hf
  obtain ⟨r,z,hr⟩ := hp _ ⟨hs.1,hs.2.le.trans ht.2⟩
  exact hr.unfenced (hv s hs) hf

theorem ahead (h : LargerSide p) (u : Flight r) (hq : p.q=r.q) (hC : p.C=r.C)
    (hA : p.A=r.A) (he : r.e<p.e) (hj : r.j≤p.j) : Nonempty (Bautin.Sky.Fence p) := by
  refine ⟨⟨h,r,hq,hC,u,u.tangent,u.ratioTerm,u.tangent_rate,u.tangent_bound,u.ratio_bound,
    u.end_high,u.ratioTerm_high,?_⟩⟩
  intro y hy
  let m := u.tangent y
  have hv : Flight.run p m y=Flight.run r m y := by simp [Flight.run,Bautin.Sky.dip,Bautin.Sky.off,Bautin.Sky.g,hA,hq]
  have hz : u.ratioTerm y*Flight.run r m y=res r m y := div_mul_cancel₀ _ (u.run_pos hy).ne'
  change u.ratioTerm y*Flight.run p m y<res p m y
  rw [hv,hz]
  unfold res Bautin.Sky.dip Bautin.Sky.off Bautin.Sky.g Params.k
  rw [hA,hq,hC]
  linarith only [hj,mul_lt_mul_of_pos_right he hy]

theorem move_cont (p : Params) : Continuous (fun t => model (move p t)) := by
  simp only [move_eq];exact (fit_cont p).comp (by fun_prop)

theorem back_cont (p : Params) : Continuous (fun t => model (move p t).flipped) := by
  simp only [move_eq,fit,model,Params.flipped];fun_prop

theorem Reach.lift (h : Reach p b) (hd : b.d<0) (s : FourCycles.Saddle.Flights p) (hc : Carry p) :
    ∀t∈Icc (0:ℝ) 1,Carry (move p t) := by
  refine ascend_forever (fun t ht=>h.banks hd s ht) (by rw [move_zero];exact hc)
    (fun _ _=>(back_cont p).continuousAt) ?_
  rintro t ht ⟨u⟩
  refine ⟨0,⟨le_rfl,ht.1⟩,?_⟩
  rw [move_zero]
  have hu : 0<rise p := div_pos (mul_pos (h.pitch hd).pole (add_pos zero_lt_one h.pos)) h.pos
  apply ahead h.toLargerSide.mirror u rfl (move_C p t).symm rfl
  · apply (div_lt_div_iff_of_pos_right h.pos).mpr
    exact neg_lt_neg (lt_add_of_pos_right _ (mul_pos ht.1 hu))
  rw [move_eq]
  exact le_rfl

end Chambers.Ascend.Duets
