import HopfVacant261

/-! If an analytic germ of order n splits into n distinct real roots
then every root is simple. We use real Rolle bounds uniformly in
the parameters. Alternating strict test values supply the roots. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace FourCycles.Confinement.Hopf
variable {v : ℝ → ℝ} {l u : ℝ} {n : ℕ}

theorem saturated (h : AnalyticOnNhd ℝ v (Ioo l u))
    (hd : ∀ t ∈ Ioo l u, iteratedDeriv n v t ≠ 0)
    (S : Finset ℝ) (hn : S.card = n) (hv : ∀ t ∈ S, t ∈ Ioo l u ∧ v t = 0) :
    ∀ t ∈ S, deriv v t ≠ 0 := by
  classical
  cases n with
  | zero => simp [Finset.card_eq_zero.mp hn]
  | succ k =>
    intro t ht hbad
    let x := S.orderEmbOfCardLe hn.ge
    have hx (i : Fin (k+1)) : x i ∈ S := S.orderEmbOfCardLe_mem _ i
    have hu : Finset.univ.image (fun i => x i) = S :=
      Finset.eq_of_subset_of_card_le (by
        rintro _ h
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact hx i) (by rw [hn,Finset.card_image_of_injective _ x.injective]; simp)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hu.symm ▸ ht)
    have each (i : Fin k) : ∃ r ∈ Ioo (x i.castSucc) (x i.succ), deriv v r = 0 :=
      exists_deriv_eq_zero (x.strictMono (by exact_mod_cast Nat.lt_succ_self i.val))
        (h.continuousOn.mono (fun _ hz => ⟨(hv _ (hx _)).1.1.trans_le hz.1,
          hz.2.trans_lt (hv _ (hx _)).1.2⟩)) ((hv _ (hx _)).2.trans (hv _ (hx _)).2.symm)
    choose y hy hy' using each
    have hy₁ : StrictMono y := by
      intro i j hij
      exact (hy i).2.trans ((x.monotone (show i.succ ≤ j.castSucc from hij)).trans_lt (hy j).1)
    have hno : t ∉ Finset.univ.image y := by
      intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      have h' := hy i
      rw [hi,←hj] at h'
      have ha : i.castSucc < j := x.lt_iff_lt.mp h'.1
      have hb : j < i.succ := x.lt_iff_lt.mp h'.2
      change i.val < j.val at ha
      change j.val < i.val + 1 at hb
      omega
    let T := insert t (Finset.univ.image y)
    have hn' : k+1 ≤ T.card := by
      rw [show T.card = (Finset.univ.image y).card + 1 from Finset.card_insert_of_notMem hno,
        Finset.card_image_of_injective _ hy₁.injective]
      simp
    have hs (r) (hr : r ∈ T) : r ∈ Ioo l u ∧ deriv v r = 0 := by
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact ⟨(hv _ ht).1,hbad⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨⟨(hv _ (hx _)).1.1.trans (hy i).1,(hy i).2.trans (hv _ (hx _)).1.2⟩,hy' i⟩
    let e := T.orderEmbOfCardLe hn'
    have he (i) := hs _ (T.orderEmbOfCardLe_mem hn' i)
    obtain ⟨z,hz,h₀⟩ := rolle_zero k (deriv v) (fun _ h' => (h _ h').deriv) e e.strictMono
      (fun i => (he i).1) (fun i => (he i).2)
    exact hd z hz (by simpa [iteratedDeriv_succ'] using h₀)

theorem uniform_simple {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X × ℝ → ℝ} {x : X} (hf : AnalyticAt ℝ f (x,0))
    (hn : analyticOrderAt (fun r => f (x,r)) 0 = n) :
    ∃ ε > (0:ℝ), ∀ᶠ y in 𝓝 x, ∀ S : Finset ℝ, S.card = n →
      (∀ r ∈ S, |r| < ε ∧ f (y,r) = 0) → ∀ t ∈ S, deriv (fun r => f (y,r)) t ≠ 0 := by
  have ha {y : X} {r : ℝ} (h : AnalyticAt ℝ f (y,r)) :
      AnalyticAt ℝ (fun t => f (y,t)) r := h.comp (analyticAt_const.prod analyticAt_id)
  have hz : radialJet f n (x,0) ≠ 0 := ith_nonzero (ha hf) hn
  obtain ⟨ε,hε,he⟩ := prod_radius
    (hf.eventually_analyticAt.and ((radialJet_analytic n hf).continuousAt.eventually_ne hz))
  refine ⟨ε,hε,?_⟩
  filter_upwards [he] with y hy S hn hs
  exact saturated (l:=-ε) (u:=ε) (fun r hr => ha (hy r (abs_lt.mpr hr)).1)
    (fun r hr => (hy r (abs_lt.mpr hr)).2) S hn
    (fun r hr => ⟨abs_lt.mp (hs _ hr).1,(hs _ hr).2⟩)

/-- Strict alternating signs at n+1 positive launches ending at r. -/
inductive Bands (v : ℝ → ℝ) : ℕ → ℝ → ℝ → Prop
  | start {s r} (h : 0 < r) (hp : 0 < v r * s) : Bands v 0 s r
  | next {n s r t} (h : Bands v n s r) (hp : r < t) (hs : 0 < v t * (-s)) : Bands v (n+1) (-s) t

variable {s r : ℝ}

theorem Bands.sign (h : Bands v n s r) : 0 < v r * s := by cases h <;> assumption

theorem Bands.pos (h : Bands v n s r) : 0 < r := by
  induction h with
  | start h _ => exact h
  | next _ hp _ ih => exact ih.trans hp

theorem Bands.roots (h : Bands v n s r) (hc : ContinuousOn v (Ioc 0 r)) :
    ∃ S : Finset ℝ, S.card = n ∧ ∀ x ∈ S, x ∈ Ioo 0 r ∧ v x = 0 := by
  classical
  induction h with
  | start => exact ⟨∅,rfl,by simp⟩
  | @next n s r t h hp hs ih =>
    obtain ⟨S,hS,hv⟩ := ih (hc.mono (Ioc_subset_Ioc_right hp.le))
    have hm : ContinuousOn v (Icc r t) := hc.mono (fun _ hx => ⟨h.pos.trans_le hx.1,hx.2⟩)
    have he : ∃ x ∈ Ioo r t, v x = 0 := by
      rcases mul_pos_iff.mp h.sign with h'|h'
      · exact intermediate_value_Ioo' hp.le hm ⟨neg_of_mul_pos_left hs (neg_nonpos.mpr h'.2.le),h'.1⟩
      exact intermediate_value_Ioo hp.le hm ⟨h'.1,pos_of_mul_pos_left hs (neg_nonneg.mpr h'.2.le)⟩
    obtain ⟨x,hx,hz⟩ := he
    have hno : x ∉ S := fun hr => (hv _ hr).1.2.not_ge hx.1.le
    refine ⟨insert x S,by rw [Finset.card_insert_of_notMem hno,hS],?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact ⟨⟨h.pos.trans hx.1,hx.2⟩,hz⟩
    exact ⟨⟨(hv _ hy).1.1,(hv _ hy).1.2.trans hp⟩,(hv _ hy).2⟩

end FourCycles.Confinement.Hopf
