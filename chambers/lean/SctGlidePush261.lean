import SctJetPush261

/-! The outward comparison uses the lower tangent
    even when the saddle has negative trace. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E : Base} {x : Plane} {V : Plane→Plane} {K S : Set Plane}

theorem leaning (ha : 0<P.a) :
    ∀ᶠ z : Base×Plane in 𝓝 (P,(1,0)),0≤z.2.2 → z.2.1-lo P*z.2.2<1 → 0<spin z.1.W z.2 := by
  let b := fun z : Base×Plane=>(z.1.d-lo P)*z.2.1^2+z.2.2*(1+(z.1.a-1-z.1.b)*z.2.1-(z.1.h-z.1.d)*z.2.2)
  have hc : Continuous b := by unfold b Base.d Base.h Base.a Base.b;fun_prop
  obtain ⟨_,_,_,hu,hh,_⟩:=colors ha
  have he : 0<b (P,(1,0)) := by simp only [b,one_pow,mul_one,zero_mul,add_zero];linarith only [hu,hh]
  have hx : ∀ᶠ z : Base×Plane in 𝓝 (P,(1,0)),0<z.2.1 :=
    continuous_snd.fst.continuousAt.eventually_const_lt zero_lt_one
  filter_upwards [hx,hc.continuousAt.eventually_const_lt he] with z hx hy hp hu
  have ht:=mul_pos (pow_pos hx 2) (sub_pos.mpr hu)
  have hs:=mul_nonneg hp hy.le
  rw [spin_form];unfold b at hs;linarith only [hs,ht]

theorem Cover.lean (h : Cover V S) (hg : Guard P.W K) (hL : FieldGap P)
    (hv : vertical P (V (1,0))) :
    ∀ᶠ q in 𝓝 (stage E),0<q.1.2 → ∀ x∈(h.step q.1.2).disk K,x≠0 → 0≤x.2 → 0<spin (fresh P q).W x := by
  have he : ∀ᶠ q in 𝓝 (stage E),∀ x∈closure (inner K)∪S,
      0<q.1.2 → liftMap V q.1.2 x∈closure (inner K) → x≠0 → 0≤x.2 → 0<spin (fresh P q).W x := by
    apply (hg.compact_inner.union h.compact).eventually_forall_of_forall_eventually
    intro x _
    by_cases hx : x∈closure (inner K)
    swap
    · have he : liftMap V (stage E).1.2 x∈(closure (inner K))ᶜ:= by simpa [stage,liftMap] using hx
      filter_upwards [((cont_lift h).tendsto (stage E,x)).eventually (isClosed_closure.isOpen_compl.eventually_mem he)] with z hz _ hh
      exact (hz hh).elim
    have hk:=fresh_limit P E x
    rcases eq_or_ne x 0 with rfl|hn
    · filter_upwards [hk.eventually spinning] with z hz _ _ hn _
      exact hz hn
    rcases eq_or_ne x (1,0) with rfl|hn'
    · have hm : Continuous (fun z : Pulse×Plane=>(V z.2).1-lo P*(V z.2).2) := by have:=h.cont;fun_prop
      have hh : 0<(V ((1,0):Plane)).1-lo P*(V (1,0)).2 := sub_pos.mpr hv.2.1
      filter_upwards [hk.eventually (leaning hL.1),hm.continuousAt.eventually_const_lt hh] with z hz hh ht hx _ hy
      apply hz hy
      have hc:=(coned hL hg hx).1
      simp only [liftMap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hc
      linarith only [hc,mul_pos ht hh]
    have ho : 0<spin P.W x := by
      rcases hg.closure_cases hx with ha|ha
      · exact hg.positive ha hn
      exact (hg.moving ha).resolve_right (fun he=>hn' (SecWeak.Gap.solve hL hn he))
    have hs : Continuous (fun z : Base×Plane=>spin z.1.W z.2) := by
      have :=Base.contW;unfold spin vel hom wedge;fun_prop
    filter_upwards [hk.eventually (hs.continuousAt.eventually_const_lt ho)] with z hz _ _ _ _
    exact hz
  filter_upwards [he] with q hq ht x hx hn hy
  exact hq x (h.reach hx) ht hx hn hy

theorem Cover.all_push (h : Cover V S) (hg : Guard P.W K) (hL : FieldGap P)
    (hv : vertical P (V (1,0))) :
    ∀ᶠ q in 𝓝 (stage E),0<q.1.2 → 0<q.2 → FieldGap (fresh P q) → (h.step q.1.2).pushes (fnew P q) K := by
  filter_upwards [h.lean (E:=E) hg hL hv] with q hq ht hz hu x hx hn d he
  have hh : vel (fresh P q).W x=(d-q.1.2*q.2) • x := by
    rw [fnew,bias_vel] at he
    rw [sub_smul];exact eq_sub_of_add_eq he
  rcases lt_or_ge x.2 0 with hy|hy
  · exact (mul_pos ht hz).trans (sub_pos.mp (rising hu hy hh))
  have hk:=hq ht x hx hn hy
  rw [spin,hh,wedge_scale₂] at hk
  simp [wedge,mul_comm] at hk
end Chambers.Sct.Cut