import CrowdAffineLimit261

/-! If all directed circuits visit a single expanding saddle,
a contracting period cannot diverge. Following the limiting
chain in both time directions places every vertex on a circuit,
even when there are other saddles on the equator. -/
open Set Filter Function Relation
open scoped Topology
noncomputable section
namespace Chambers.Limit.SoleKnot
open Chambers.Return
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff}
  {T : ι → ℝ} {x : ℝ → Space} {p q : Space}

theorem reaches {S : Set Space} {r : Space→Space→Prop} (hS : S.Finite) (hp : p∈S)
    (hh : ∀a∈S,∃b∈S,r a b) : ∃w,TransGen r p w ∧ TransGen r w w := by
  let : Finite S := hS.to_subtype
  have he (a : S) : ∃b:S,r a b := by
    obtain ⟨b,hb,he⟩ := hh _ a.property
    exact ⟨⟨b,hb⟩,he⟩
  choose next hnext using he
  let z (n : ℕ) := next^[n] ⟨p,hp⟩
  have hs (n : ℕ) : r (z n) (z (n+1)) := by
    simp only [z,iterate_succ_apply']
    exact hnext _
  have hr (m n : ℕ) (h : m < n) : TransGen r (z m) (z n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases (Nat.le_of_lt_succ h).eq_or_lt with he|he
      · subst n; exact .single (hs m)
      · exact (ih he).tail (hs n)
  obtain ⟨m,n,hmn,h⟩ := Finite.exists_ne_map_eq_of_infinite z
  rcases lt_or_gt_of_ne hmn with hh|hh
  · exact ⟨z n,hr 0 n (by omega),h ▸ hr m n hh⟩
  exact ⟨z m,hr 0 m (by omega),h.symm ▸ hr n m hh⟩

theorem stack (hp : TransGen (edge f) p p) : ∃N:Network f,p∈N.knots := by
  let V := {a | TransGen (edge f) p a ∧ TransGen (edge f) a p}
  have lift {a b : Space} (h : TransGen (edge f) a b) (ha : a ∈ V) (hb : b ∈ V) :
      TransGen (graphOn f V) a b := by
    induction h with
    | single h => exact .single ⟨ha,hb,h⟩
    | @tail b c h e ih =>
      have hv : b ∈ V := ⟨ha.1.trans h, (TransGen.single e).trans hb.2⟩
      exact (ih hv).tail ⟨hv,hb,e⟩
  exact ⟨⟨V,⟨p,hp,hp⟩,fun _ ha _ hb => lift (ha.2.trans hb.1) ha hb⟩,hp,hp⟩

def Expands (f : Coeff) := ∃p:Space,∀ N:Network f,∀ q∈N.knots,q=p ∧ 0<divS f q

theorem terminal (hx : limitOrbit l F T x) (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f)
    (hh : Expands f) (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hp : p∈fixed f) (he : Tendsto x atTop (𝓝 p)) : 0<divS f p := by
  let S := {p∈fixed f|∃y,limitOrbit l F T y ∧ Tendsto y atTop (𝓝 p)}
  have hfin := simple_finite_fixed h₁ h₂
  have hS : S.Finite := hfin.subset fun _ h=>h.1
  have hs : p∈S := ⟨hp,x,hx,he⟩
  have hsucc : ∀a∈S,∃b∈S,edge f a b := by
    rintro a ⟨ha,z,hz,hza⟩
    obtain ⟨v,hv,hv',hv''⟩ := WithCut.follows h₁ h₂ hf ht hz ha hza
    obtain ⟨u,hu,hu',hu''⟩ := WithCut.precedes h₁ h₂ hf ht hv ha hv''
    obtain ⟨b,hb,hb'⟩ := (hv.ends hf ht hfin).2
    exact ⟨b,⟨hb,v,hv,hb'⟩,hu.simple_saddle h₁ h₂ hf ht hu'.solution ha hu'',
      hv.simple_saddle h₁ h₂ hf ht hv'.solution hb hb',v,hv',hv'',hb'⟩
  have hpred : ∀a∈S,∃b∈S,edge f b a := by
    rintro a ⟨ha,z,hz,hza⟩
    obtain ⟨v,hv,hv',hv''⟩ := WithCut.follows h₁ h₂ hf ht hz ha hza
    obtain ⟨u,hu,hu',hu''⟩ := WithCut.precedes h₁ h₂ hf ht hv ha hv''
    obtain ⟨b,hb,hb'⟩ := (hu.ends hf ht hfin).1
    obtain ⟨y,hy,hy',hy''⟩ := WithCut.precedes h₁ h₂ hf ht hu hb hb'
    exact ⟨b,⟨hb,y,hy,hy''⟩,hy.simple_saddle h₁ h₂ hf ht hy'.solution hb hy'',
      hu.simple_saddle h₁ h₂ hf ht hu'.solution ha hu'',u,hu',hb',hu''⟩
  obtain ⟨a,ha,ha'⟩ := reaches hS hs hsucc
  obtain ⟨b,hb,hb'⟩ := reaches (r:=fun a b=>edge f b a) hS hs hpred
  have reverse {a b : Space} (h : TransGen (fun a b=>edge f b a) a b) : TransGen (edge f) b a := by
    induction h with
    | single h=>exact .single h
    | tail h e ih=>exact (TransGen.single e).trans ih
  obtain ⟨u,hu⟩ := hh
  obtain ⟨M,hM⟩ := stack ha'
  obtain ⟨N,hN⟩ := stack (reverse hb')
  have hEq := (hu _ _ hM).1.trans (hu _ _ hN).1.symm
  obtain ⟨K,hK⟩ := stack ((hEq ▸ ha).trans (reverse hb))
  exact (hu _ _ hK).2

theorem expanding_impossible (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hz : ∀ᶠ n in (l:Filter ι), ∃ z, ClosedOrbit (F n) z (T n) ∧ growth (F n) z (T n)≤1) : False := by
  have hz' : ∀ᶠ n in (l:Filter ι), ∃ x, ClosedOrbit (F n) x (T n) ∧
      ∀ t∈Icc 0 (T n), duration (divS (F n) ∘ x) t≤0 := by
    filter_upwards [hz] with n h
    obtain ⟨z,hz,he⟩ := h
    exact nonexpanding hz he
  obtain ⟨z,hz'⟩ := hz'.choice
  have hz := hz'.mono fun _ h => h.1
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have hh : limitOrbit l F T x := ⟨z,hz,hx'⟩
  obtain ⟨q,hq,he⟩ := (hh.ends hf ht (simple_finite_fixed h₁ h₂)).2
  have hp := terminal hh h₁ h₂ h₃ hf ht hq he
  obtain ⟨c,hc,hc'⟩ := exists_between hp
  obtain ⟨a,ha⟩ := eventually_atTop.mp (he.eventually ((smooth_divS f).continuousAt.eventually_const_lt hc'))
  let r := max 0 a
  have hr : 0≤r := le_max_left ..
  obtain ⟨w,hw⟩ := (disk_compact.image (smooth_divS f)).bddBelow
  have hlow : ∀ t∈Icc 0 r, w-1<divS f (x t) :=
    fun t _ => (sub_lt_self w one_pos).trans_le (hw (mem_image_of_mem _ (hx.mem t)))
  let b := r+(|(w-1)*r|+1)/c
  have hb : r≤b := le_add_of_nonneg_right (by positivity)
  have hhigh : ∀ t∈Icc r b, c<divS f (x t) := fun t h => ha t ((le_max_right ..).trans h.1)
  obtain ⟨n,⟨hn,hprefix⟩,ht,hlo,hhi⟩ := (hz'.and ((ht.eventually (eventually_ge_atTop b)).and
    ((compact_lower hf hz hx' hlow).and (compact_lower hf hz hx' hhigh)))).exists
  have hd := (smooth_divS (F n)).comp hn.toTrajectory.cont
  have h₄ := duration_lower hd hr hlo
  have h₅ := duration_lower hd hb hhi
  have h₆ := hprefix b ⟨hr.trans hb,ht⟩
  have h₇ : c*(b-r)=|(w-1)*r|+1 := by unfold b;rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne']
  have h₈ : duration (divS (F n) ∘ z n) 0=0 := by simp [duration]
  linarith only [h₄,h₅,h₆,h₇,h₈,neg_abs_le ((w-1)*r)]

theorem expanding_bound (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f) :
    ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → growth g z T≤1 → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬∃ z, ClosedOrbit a.1 z a.2 ∧ growth a.1 z a.2≤1 := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => expanding_impossible h₁ h₂ h₃
      (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl) hh)
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz hs => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz,hs⟩

theorem pointed_limit (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f) (h₃ : Expands f) (hpw : ¬weak f p)
    (he : ∃ᶠ w : Coeff × Space in 𝓝 (f,p), pointed w.1 w.2) :
    ∃ z T, ClosedOrbit f z T ∧ z 0=p := by
  obtain ⟨D,hD⟩ := expanding_bound h₁ h₂ h₃
  by_contra hn
  apply he
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  obtain ⟨z,hz⟩ := hh.choice
  obtain ⟨T,hT⟩ := hz.choice
  have hf : Tendsto Prod.fst (l:Filter (Coeff × Space)) (𝓝 f) := continuousAt_fst.tendsto.mono_left hl
  have hp : Tendsto Prod.snd (l:Filter (Coeff × Space)) (𝓝 p) := continuousAt_snd.tendsto.mono_left hl
  have hz := hT.mono fun _ h => h.1
  have hd : ∀ᶠ n in (l:Filter (Coeff × Space)), T n∈Icc 0 D := by
    filter_upwards [hT,hf.eventually hD] with n ht hb
    exact ⟨ht.1.pos.le,(hb _ _ ht.1 ht.2.1).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hz.mono fun _ h => h.toTrajectory.solution) hf
  have h₀ : x 0=p := tendsto_nhds_unique (hx' 0) (hp.congr' (hT.mono fun _ h => h.2.2.symm))
  have hm := not_stationary_local (fun hv => simple_coordinates h₁ h₂ ⟨hx.mem 0,hv⟩ (by rwa [h₀])) hf hz (hd.mono fun _ h => h.2) hx hx'
  obtain ⟨P,hP⟩ := closed_of_limit hf hz hd hm hx'
  exact hn ⟨x,P,hP,h₀⟩

end Chambers.Limit.SoleKnot

