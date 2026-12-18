import RichCone261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E : Base} {x : Plane} {V : Plane→Plane} {K S : Set Plane}
theorem rising_at (h : 0<SecWeak.D P.a P.b (-P.h) x) (hp : x.2<0) {s : ℝ}
    (hv : vel P.W x=s • x) : 0<s := by
  have hx : x≠0 := fun e=>by simp [e] at hp
  have he := SecWeak.rad P.a P.b (-P.h) (-P.d) x 1
  change x.1*(vel P.W x).1+x.2*(vel P.W x).2=_ at he
  rw [hv] at he
  apply pos_of_mul_pos_left _ (sq_pos hx).le
  unfold Affine.sq
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he
  linarith only [he,mul_pos (neg_pos.mpr hp) h]

theorem Cover.rich_moves (h : Cover V S) (hg : Guard P.W K) (hL : Sectorial P) (hE : ∀ p∈rim K,checked P E V p) :
    ∀ᶠ q in 𝓝 (stage E),0<q.1.2 → (h.step q.1.2).exits (fnew P q) P.W K := by
  have hh : ∀ᶠ q in 𝓝 (stage E),∀ x∈rim K∪S,liftMap V q.1.2 x∈rim K → testMap P V q x := by
    apply (hg.compact_rim.union h.compact).eventually_forall_of_forall_eventually
    intro x _
    by_cases he : x∈rim K
    · exact ((hE _ he).near h).mono fun _ hx _=>hx
    have hk : liftMap V (stage E).1.2 x∈(rim K)ᶜ:= by simpa [stage,liftMap] using he
    filter_upwards [((cont_lift h).tendsto (stage E,x)).eventually (hg.compact_rim.isClosed.isOpen_compl.eventually_mem hk)] with z hz hp
    exact (hz hp).elim
  filter_upwards [hh] with q hq ht x hx
  change liftMap V q.1.2 x∈rim K at hx
  obtain ⟨hd,hm⟩:=hq _ (h.reach hx) hx
  obtain ⟨hc,he⟩:=move_rate (P:=P) (q:=q) hd
  let p:=liftMap V q.1.2 x
  let u:=reaction P V q x
  refine ⟨hc,?_⟩
  change 0<wedge (fderiv ℝ (liftMap V q.1.2) x (vel (fnew P q) x)) (vel P.W p) ∨
    0<(fderiv ℝ (liftMap V q.1.2) x (vel (fnew P q) x)).1 ∧ ∀ r∈closure (inner K),r.1≤p.1
  rw [he]
  rcases hm.pass (hL.cone hg (Guard.rim_closure hx)) with hp|⟨hp,hk⟩
  · left
    change 0<wedge (vel P.W p+q.1.2 • u) (vel P.W p)
    rw [show wedge (vel P.W p+q.1.2 • u) (vel P.W p)=q.1.2*wedge u (vel P.W p) by simp [wedge];ring]
    exact mul_pos ht hp
  right
  change p=(1,0) at hk
  change 0<(vel P.W p+q.1.2 • u).1 ∧ _
  rw [hk,show vel P.W (1,0)=0 from (SecWeak.other ..).1,zero_add]
  refine ⟨mul_pos ht hp,fun z hz=>?_⟩
  obtain ⟨_,_,hl,hu,_⟩:=colors hL.1
  simpa using (hL.cone hg hz).weak hl hu
theorem Cover.rich_up (h : Cover V S) (hg : Guard P.W K) (hL : Sectorial P) (hd : 0<P.d)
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
      filter_upwards [hk.eventually (rotational rfl hd),hm.continuousAt.eventually_const_lt hh,
        hk.eventually (hr.continuousAt.eventually_const_lt hu)] with z hz hh hw ht hx _
      rcases lt_or_ge z.2.2 0 with hy|hy
      · exact .inr ⟨hy,hw⟩
      left;apply hz hy
      have hc:=(hL.cone hg hx).1
      simp only [liftMap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hc
      linarith only [hc,mul_pos ht hh,mul_nonpos_of_nonpos_of_nonneg (colors hL.1).2.2.1.le hy]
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

theorem Cover.rich_push (h : Cover V S) (hg : Guard P.W K) (hL : Sectorial P) (hd : 0<P.d)
    (hv : vertical P (V (1,0))) :
    ∀ᶠ q in 𝓝 (stage E),0<q.1.2 → 0<q.2 → (h.step q.1.2).pushes (fnew P q) K := by
  filter_upwards [h.rich_up (E:=E) hg hL hd hv] with q hq ht hz x hx hn d he
  have hh : vel (fresh P q).W x=(d-q.1.2*q.2) • x := by
    rw [fnew,bias_vel] at he
    rw [sub_smul];exact eq_sub_of_add_eq he
  rcases hq ht x hx hn with hk|⟨hy,hu⟩
  swap
  · exact (mul_pos ht hz).trans (sub_pos.mp (rising_at hu hy hh))
  rw [spin,hh,wedge_scale₂] at hk
  simp [wedge,mul_comm] at hk
end Chambers.Sct.Cut