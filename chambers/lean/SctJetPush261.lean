import SctJetExit261

/-! Near the displaced saddle a wrong radial
    velocity can only occur above the axis.
    The shifted tangent barrier excludes it. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E : Base} {x : Plane} {V : Plane→Plane} {K S : Set Plane}

theorem spinning : ∀ᶠ z : Base×Plane in 𝓝 (P,0), z.2≠0 → 0<spin z.1.W z.2 := by
  let b := fun z : Base×Plane=>1-z.2.1+z.1.d*z.2.2
  let c := fun z : Base×Plane=>1+(z.1.a-1-z.1.b)*z.2.1-(z.1.h-z.1.d)*z.2.2
  have hb : Continuous b := by unfold b Base.d;fun_prop
  have hc : Continuous c := by unfold c Base.d Base.a Base.b Base.h;fun_prop
  have h₁ : 0<b (P,0) := by simp [b]
  have h₂ : 0<c (P,0) := by simp [c]
  filter_upwards [hb.continuousAt.eventually_const_lt h₁,hc.continuousAt.eventually_const_lt h₂] with z h₁ h₂ hn
  have he : spin z.1.W z.2=z.2.1^2*b z+z.2.2^2*c z := by rw [spin_form];unfold b c;ring
  rw [he]
  rcases eq_or_ne z.2.1 0 with hx|hx
  · have hy : z.2.2≠0 := fun e=>hn (Prod.ext hx e)
    positivity
  positivity

theorem fresh_limit (P E : Base) (x : Plane) :
    Tendsto (fun w : Pulse×Plane => (fresh P w.1,w.2)) (𝓝 (stage E,x)) (𝓝 (P,x)) := by
  have hc : Continuous (fun w : Pulse×Plane => (fresh P w.1,w.2)) := by unfold fresh;fun_prop
  simpa only [fresh,stage,zero_smul,add_zero] using hc.tendsto (stage E,x)

theorem Cover.up (h : Cover V S) (hg : Guard P.W K) (hL : FieldGap P) (hd : 0<P.d)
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
      filter_upwards [hk.eventually (rotational rfl hd),hm.continuousAt.eventually_const_lt hh] with z hz hh ht hx _ hy
      apply hz hy
      have hc:=(coned hL hg hx).1
      simp only [liftMap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hc
      linarith only [hc,mul_pos ht hh,mul_nonpos_of_nonpos_of_nonneg (colors hL.1).2.2.1.le hy]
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

theorem Cover.push (h : Cover V S) (hg : Guard P.W K) (hL : FieldGap P) (hd : 0<P.d)
    (hv : vertical P (V (1,0))) :
    ∀ᶠ q in 𝓝 (stage E),0<q.1.2 → 0<q.2 → FieldGap (fresh P q) → (h.step q.1.2).pushes (fnew P q) K := by
  filter_upwards [h.up (E:=E) hg hL hd hv] with q hq ht hz hu x hx hn d he
  have hh : vel (fresh P q).W x=(d-q.1.2*q.2) • x := by
    rw [fnew,bias_vel] at he
    rw [sub_smul];exact eq_sub_of_add_eq he
  rcases lt_or_ge x.2 0 with hy|hy
  · exact (mul_pos ht hz).trans (sub_pos.mp (rising hu hy hh))
  have hk:=hq ht x hx hn hy
  rw [spin,hh,wedge_scale₂] at hk
  simp [wedge,mul_comm] at hk
end Chambers.Sct.Cut