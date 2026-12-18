import HoldSilver261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Wheel Cut
variable {P F:Base} {S B:Set Plane} {V:Plane→Plane} {x:Plane}
theorem rush_pair (h:Cover V S) (hP:Air P) (hB:IsCompact B) (hv:vertical P (V (1,0))):
    ∀ᶠ z:Pairing×Plane in 𝓝 ((P,stage F),x),0<z.1.2.1.2 → 0<z.1.1.a → raised V z∈plate B →
      cone z.1.1 (raised V z).2 → z.2≠0 → rush (fresh z.1.1 z.1.2) z.2:=by
  by_cases hx:(P,x)∈plate B
  swap
  · filter_upwards [(raised_at h).eventually ((plate_closed hB).isOpen_compl.eventually_mem hx)] with z hz _ _ hp
    exact (hz hp).elim
  have hk:=pushed_at (P:=P) (F:=F) (x:=x)
  rcases eq_or_ne x 0 with rfl|hn
  · filter_upwards [hk.eventually spinning] with z hz _ _ _ _ he
    exact .inl (hz he)
  rcases eq_or_ne x (1,0) with rfl|hn'
  · let J:=fun z:Pairing×Plane=>(V z.2).1-lo z.1.1*(V z.2).2
    have hm:Continuous J:=by unfold J;have:=h.cont;have:=cont_lo;fun_prop
    have hh:0<J ((P,stage F),(1,0)):=sub_pos.mpr hv.2.1
    have hr:Continuous (fun z:Base×Plane=>SecWeak.D z.1.a z.1.b (-z.1.h) z.2):=by
      unfold SecWeak.D Base.a Base.b Base.h;fun_prop
    have hu:0<SecWeak.D P.a P.b (-P.h) (1,0):=by simpa [SecWeak.D] using hP.pos
    filter_upwards [hk.eventually (rotational rfl hP.time),hm.continuousAt.eventually_const_lt hh,
      hk.eventually (hr.continuousAt.eventually_const_lt hu)] with z hz hh hw ht ha _ hx _
    rcases lt_or_ge z.2.2 0 with hy|hy
    · exact .inr ⟨hy,hw⟩
    left;apply hz hy
    change z.2.1<1
    have hc:=hx.1
    simp only [raised,liftMap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hc
    unfold J at hh
    linarith only [hc,mul_pos ht hh,mul_nonpos_of_nonpos_of_nonneg (colors ha).2.2.1.le hy]
  have ho:=plate_spin hP hx hn hn'
  have hs:Continuous (fun z:Base×Plane=>spin z.1.W z.2):=by
    have:=Base.contW;unfold spin vel hom Affine.wedge;fun_prop
  filter_upwards [hk.eventually (hs.continuousAt.eventually_const_lt ho)] with z hz _ _ _ _ _
  exact .inl hz

theorem uniform_pair (h:Cover V S) (hP:Air P) (hv:vertical P (V (1,0)))
    (hd:∀p∈sky P,checked P F V p):∀ᶠ w:Pairing in 𝓝 (P,stage F),0<w.2.1.2 → Sectorial w.1 →
    ∀K,Guard w.1.W K → Armored w.1 (h.step w.2.1.2) (fnew w.1 w.2) w.2.1.2 K ∧
        ∀x∈(h.step w.2.1.2).disk K,x≠0 → rush (fresh w.1 w.2) x:=by
  obtain ⟨B,hB,hh⟩:=confines hP.high
  have hs:=hB.union h.compact
  have hc:∀ᶠ w:Pairing in 𝓝 (P,stage F),∀x∈B∪S,raised V (w,x)∈loops → heavy w.1 V w.2 x:=
    hs.eventually_forall_of_forall_eventually (fun x _=>caught_pair (x:=x) h hd)
  have hr:∀ᶠ w:Pairing in 𝓝 (P,stage F),∀x∈B∪S,0<w.2.1.2 → 0<w.1.a → raised V (w,x)∈plate B →
      cone w.1 (raised V (w,x)).2 → x≠0 → rush (fresh w.1 w.2) x:=
    hs.eventually_forall_of_forall_eventually (fun x _=>rush_pair (x:=x) h hP hB hv)
  filter_upwards [hc,hr,(continuous_fst.tendsto (P,stage F)).eventually hh] with w hc hr hb ht hl K hg
  constructor
  · intro x hx
    change liftMap V w.2.1.2 x∈rim K at hx
    exact (hc x (h.reach (hb K hg (Guard.rim_closure hx))) ⟨hl,K,hg,hx⟩).armor h ht
  intro x hx hn
  change liftMap V w.2.1.2 x∈closure (Wheel.inner K) at hx
  exact hr x (h.reach (hb K hg hx)) ht hl.pos (plate_contains hl hg (hb K hg) hx) (hl.cone hg hx) hn
end Chambers.Sct.Hold