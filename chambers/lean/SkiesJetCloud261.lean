import SkiesJetBound261

/-! The guard perturbation estimates of HoldRush with the
sectorial radius bound replacing the resultant hypothesis. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Jet
open Wheel Cut
open Skies.Median.Jet.Compact (Gap)
variable {P F:Base} {S B:Set Plane} {V:Plane→Plane} {x p:Plane}
structure LocalAir (P:Base):Prop extends Gap P where
  merit:P.first<0
  time:0<P.d
  apart:parted P
theorem LocalAir.ne (h:LocalAir P) (hp:p∈sky P):p≠0:=fun e=>sky_clear h.merit (e ▸ hp)
theorem compact_sky (h:Gap P) : IsCompact (sky P) := by
  obtain ⟨B,hb,hh⟩:=Skies.Median.Jet.Compact.confines h
  apply hb.of_isClosed_subset sky_closed
  intro p hp
  by_contra he
  have hv:∃ᶠ z:Base×Plane in 𝓝 (P,p),z∈loops:=mem_closure_iff_frequently.mp hp
  obtain ⟨z,⟨hl,K,hg,hq⟩,hz,hn⟩:=(hv.and_eventually (((continuous_fst.tendsto (P,p)).eventually hh).and
    ((continuous_snd.tendsto (P,p)).eventually (hb.isClosed.isOpen_compl.eventually_mem he)))).exists
  exact hn (hz hl K hg (Guard.rim_closure hq))
theorem plate_spin (h:LocalAir P) (hp:(P,p)∈plate B) (hn:p≠0) (hs:p≠(1,0)):0<spin P.W p:=by
  rcases hp with he|⟨q,_,hq,r,⟨hl,hu⟩,he⟩
  · exact (hn he).elim
  change p=r • q at he
  rcases hu.eq_or_lt with rfl|hu
  · rw [one_smul] at he
    rw [←he] at hq;exact sky_spin hq h.apart hn hs
  have hv:0<r:=lt_of_le_of_ne hl (fun e=>hn (by rw [he,←e,zero_smul]))
  have ht:0≤spin P.W q:=by simpa using sky_track hq 0
  rw [he]
  exact (show Rotor P.W from SecWeak.rotor ..).inner (h.ne hq) ht ⟨hv,hu⟩
theorem rush_pair (h:Cover V S) (hP:LocalAir P) (hB:IsCompact B) (hv:vertical P (V (1,0))):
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

theorem uniform_pair (h:Cover V S) (hP:LocalAir P) (hv:vertical P (V (1,0)))
    (hd:∀p∈sky P,checked P F V p):∀ᶠ w:Pairing in 𝓝 (P,stage F),0<w.2.1.2 → Sectorial w.1 →
    ∀K,Guard w.1.W K → Armored w.1 (h.step w.2.1.2) (fnew w.1 w.2) w.2.1.2 K ∧
        ∀x∈(h.step w.2.1.2).disk K,x≠0 → rush (fresh w.1 w.2) x:=by
  obtain ⟨B,hB,hh⟩:=Skies.Median.Jet.Compact.confines hP.toGap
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
    exact (hc x (h.reach (hb hl K hg (Guard.rim_closure hx))) ⟨hl,K,hg,hx⟩).armor h ht
  intro x hx hn
  change liftMap V w.2.1.2 x∈closure (Wheel.inner K) at hx
  exact hr x (h.reach (hb hl K hg hx)) ht hl.pos (plate_contains hl hg (hb hl K hg) hx) (hl.cone hg hx) hn

theorem LocalAir.capture (h:LocalAir P) (hv:vertical P (V (1,0))) (hi:ContDiffAt ℝ 1 V (1,0))
    (hj:∀p∈sky P,checked P F V p):
    ∀ᶠ w:Base×Base×ℝ in 𝓝 (P,F,0),0<w.2.2 → Sectorial w.1 → (∃K,Guard w.1.W K) →
      crossing (w.1+w.2.2 • w.2.1) :=by
  let T:=insert ((1,0):Plane) (sky P)
  have hT:IsCompact T:=(compact_sky h.toGap).insert _
  have hn:0∉T:=fun h₀=>by
    rcases h₀ with hp|hp
    · simpa using congrArg Prod.fst hp
    exact sky_clear h.merit hp
  have hd:∀x∈T,ContDiffAt ℝ 1 V x:=by
    rintro x (rfl|hx)
    · exact hi
    exact (hj _ hx).1
  obtain ⟨U,S,hu,hU⟩:=Cover.localize hT hn hd
  have hr:∀x∈sky P,checked P F U x:=by
    intro x hx
    have hv:=hU x (mem_insert_of_mem _ hx)
    obtain ⟨h₁,h₂⟩:=hj x hx
    refine ⟨h₁.congr_of_eventuallyEq hv,?_⟩
    rw [stage_reaction,hv.self_of_nhds,hv.fderiv_eq,←stage_reaction];exact h₂
  have ha:=uniform_pair hu h ((hU (1,0) (mem_insert ..)).self_of_nhds.symm ▸ hv) hr
  have ht:Tendsto (fun w:Base×Base×ℝ=>(w.1,w.2,(0:ℝ))) (𝓝 (P,F,0)) (𝓝 (P,stage F)):=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto _
  filter_upwards [ht.eventually ha] with w hw hp hq hb
  obtain ⟨K,hg⟩:=hb
  obtain ⟨hh,hl⟩:=hw hp hq K hg
  have he:fnew w.1 (w.2,0)=(w.1+w.2.2 • w.2.1).W:=by ext i;fin_cases i <;>simp [fnew,fresh,bias]
  change Armored w.1 _ (fnew w.1 (w.2,0)) _ _ at hh
  rw [he] at hh
  exact armored_crossing hh hg hq hp hl
end Chambers.Sct.Hold.Jet
