import HoldControl261
import SctGlidePush261

/-! The inward wall comparison also holds at zero saddle trace.
    Use the tilted eigenline inequality near the corner. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E : Base} {x : Plane} {V : Plane→Plane} {K S : Set Plane}
theorem Cover.lean_up (h : Cover V S) (hg : Guard P.W K) (hL : Sectorial P)
    (hv : vertical P (V (1,0))) :
    ∀ᶠ q in 𝓝 (stage E),0<q.1.2 → ∀ x∈(h.step q.1.2).disk K,x≠0 → 0<spin (fresh P q).W x ∨ x.2<0 ∧ 0<SecWeak.D (fresh P q).a (fresh P q).b (-(fresh P q).h) x := by
  have he : ∀ᶠ q in 𝓝 (stage E),∀ x∈closure (inner K)∪S,
      0<q.1.2 → liftMap V q.1.2 x∈closure (inner K) → x≠0 → 0<spin (fresh P q).W x ∨ x.2<0 ∧ 0<SecWeak.D (fresh P q).a (fresh P q).b (-(fresh P q).h) x := by
    apply (hg.compact_inner.union h.compact).eventually_forall_of_forall_eventually
    intro x _
    by_cases hx : x∈closure (inner K)
    swap
    · have he : liftMap V (stage E).1.2 x∈(closure (inner K))ᶜ:= by simpa [stage,liftMap] using hx
      filter_upwards [((cont_lift h).tendsto (stage E,x)).eventually (isClosed_closure.isOpen_compl.eventually_mem he)] with z hz _ hh
      exact (hz hh).elim
    have hk:=fresh_limit P E x
    rcases eq_or_ne x 0 with rfl|hn
    · filter_upwards [hk.eventually spinning] with z hz _ _ hn
      exact .inl (hz hn)
    rcases eq_or_ne x (1,0) with rfl|hn'
    · have hm : Continuous (fun z : Pulse×Plane=>(V z.2).1-lo P*(V z.2).2) := by have:=h.cont;fun_prop
      have hh : 0<(V ((1,0):Plane)).1-lo P*(V (1,0)).2 := sub_pos.mpr hv.2.1
      have hr : Continuous (fun z:Base×Plane=> SecWeak.D z.1.a z.1.b (-z.1.h) z.2) := by unfold SecWeak.D Base.a Base.b Base.h;fun_prop
      have hu : 0<SecWeak.D P.a P.b (-P.h) (1,0) := by simpa [SecWeak.D] using hL.pos
      filter_upwards [hk.eventually (leaning hL.pos),hm.continuousAt.eventually_const_lt hh,
        hk.eventually (hr.continuousAt.eventually_const_lt hu)] with z hz hh hw ht hx _
      rcases lt_or_ge z.2.2 0 with hy|hy
      · exact .inr ⟨hy,hw⟩
      left;apply hz hy
      have hc:=(hL.cone hg hx).1
      simp only [liftMap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hc
      linarith only [hc,mul_pos ht hh]
    have ho : 0<spin P.W x := by
      rcases hg.closure_cases hx with ha|ha
      · exact hg.positive ha hn
      exact (hg.moving ha).resolve_right (fun he=>hn' (hL.knot K hg x ha he))
    have hs : Continuous (fun z : Base×Plane=>spin z.1.W z.2) := by
      have :=Base.contW;unfold spin vel hom wedge;fun_prop
    filter_upwards [hk.eventually (hs.continuousAt.eventually_const_lt ho)] with z hz _ _ _
    exact .inl hz
  filter_upwards [he] with q hq ht x hx hn
  exact hq x (h.reach hx) ht hx hn

theorem Cover.lean_push (h : Cover V S) (hg : Guard P.W K) (hL : Sectorial P)
    (hv : vertical P (V (1,0))) :
    ∀ᶠ q in 𝓝 (stage E),0<q.1.2 → 0<q.2 → (h.step q.1.2).pushes (fnew P q) K := by
  filter_upwards [h.lean_up (E:=E) hg hL hv] with q hq ht hz x hx hn d he
  have hh : vel (fresh P q).W x=(d-q.1.2*q.2) • x := by
    rw [fnew,bias_vel] at he
    rw [sub_smul];exact eq_sub_of_add_eq he
  rcases hq ht x hx hn with hk|⟨hy,hu⟩
  swap
  · exact (mul_pos ht hz).trans (sub_pos.mp (rising_at hu hy hh))
  rw [spin,hh,wedge_scale₂] at hk
  simp [wedge,mul_comm] at hk
theorem Cover.leanCuts (h : Cover V S) (hg : Guard P.W K) (hL : Sectorial P)
    (hv : vertical P (V (1,0))) (hE : ∀ p∈rim K,checked P E V p) :
    ∀ᶠ q : Base×ℝ in 𝓝 (E,0),0<q.2 → ¬FreeWall (P+q.2 • q.1) := by
  have hx := (h.rich_moves hg hL hE).and (h.lean_push (E:=E) hg hL hv)
  rw [stage,nhds_prod_eq] at hx
  obtain ⟨A,ha,B,hb,hm⟩:=eventually_prod_iff.mp hx
  filter_upwards [ha] with q hq ht hh
  let Q:= P+q.2 • q.1
  have hv : ∀ᶠ u in 𝓝[>] (0:ℝ),(h.step q.2).outside Q.W P.W K u := by
    have hc : Continuous (fun u:ℝ=>u/q.2) := continuous_id.div_const _
    have hl : Tendsto (fun u:ℝ=>u/q.2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [zero_div] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin,hl.eventually hb] with u hu hv
    have he := hm hq hv
    have ht' : fnew P (q,u/q.2)=bias Q.W u:=by rw [fnew,mul_div_cancel₀ _ ht.ne'];rfl
    exact ⟨ht' ▸ he.1 ht,ht' ▸ he.2 ht (div_pos hu ht)⟩
  exact Wheel.Deform.no_disk hv hh.1 (Q.value.trans_lt hh.2) (SecWeak.rotor ..) hg

theorem outward.leanCuts (h : outward P E V K) (hg : Guard P.W K) (hL : Sectorial P) :
    ∀ᶠ q : Base×ℝ in 𝓝 (E,0),0<q.2 → ¬FreeWall (P+q.2 • q.1) := by
  let T:=insert ((1,0):Plane) (rim K)
  have hT : IsCompact T := hg.compact_rim.insert _
  have hQ : 0∉T := by
    rintro (he|he)
    · simpa using congrArg Prod.fst he
    exact hg.nonzero he.1 rfl
  have hc : ∀ x∈T, ContDiffAt ℝ 1 V x := by
    rintro x (rfl|hx)
    · exact h.2.1
    exact (h.2.2 x hx).1
  obtain ⟨U,S,hu,he⟩:=Cover.localize hT hQ hc
  have hv:=he (1,0) (mem_insert ..)
  apply hu.leanCuts hg hL (hv.self_of_nhds.symm ▸ h.1)
  intro x hx
  have hv:=he x (mem_insert_of_mem _ hx)
  obtain ⟨h₁,h₂⟩:=h.2.2 x hx
  refine ⟨h₁.congr_of_eventuallyEq hv,?_⟩
  rw [stage_reaction,hv.self_of_nhds,hv.fderiv_eq,←stage_reaction];exact h₂

theorem outward.leanPast (h : ∀ K,Guard P.W K → ∃ V,outward P E V K) (hL : Sectorial P)
    {L : ℝ→Base} (h₀ : L 0=P) (h₁ : HasDerivAt L E 0) (he : ∃ᶠ t in 𝓝[>] (0:ℝ),FreeWall (L t)) :
    ∀ K,¬Guard P.W K := by
  intro K hK
  obtain ⟨V,h⟩:=h K hK
  have ht : Tendsto (fun t => (t⁻¹ • (L t-P),t)) (𝓝[>] (0:ℝ)) (𝓝 (E,0)) := by
    have hx := h₁.tendsto_slope_zero_right
    simp only [zero_add,h₀] at hx
    exact hx.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨t,hx,ht',hy⟩:=(he.and_eventually (eventually_mem_nhdsWithin.and (ht.eventually (h.leanCuts hK hL)))).exists
  have hq : 0<t:=ht'
  apply hy hq
  simpa only [smul_smul,mul_inv_cancel₀ hq.ne',one_smul,add_sub_cancel] using hx
end Chambers.Sct.Cut
