import SctSingle261

/-! All marked weak fields with negative companion
    trace in the positive sector are clean and select
    the same one-orbit component. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Wheel Chambers.Affine
open Node.Elliptic (Sole falling)
variable {f : Coeff}

theorem Sector.thin (h : Sector f) (hf : Sole f) (ht : 0≤tr f 0) (hk : falling f) : noPair f := by
  obtain ⟨ha,hb⟩ := h.opposed hf.1 ht hk
  have hn := hb.no_neutral hf.surrounds
  have hz := (field_eval _ _).trans hf.1
  exact fun _ hi _ hj => ha ⟨Return.orbit_isolated hn hi.1,hz,hi.2⟩ ⟨Return.orbit_isolated hn hj.1,hz,hj.2⟩

theorem Entry.matched (h : Entry f) (h₀ : tr f 0=0) (he : Hopf.first f 0<0) (hk : falling f) : Hopf.Clean f 0 := by
  apply h.clean h₀
  intro K hK
  have hi := h.sector.infty.1
  have hl := leading_of_good_infinity hi
  have hr := h.rotor
  have hv := nearby hl h.sole.simple h.sole.2.1
  have hm : ∀ᶠ d in 𝓝[>] (0:ℝ), noPair (bias f d) := by
    have ht : Tendsto (bias f) (𝓝[>] (0:ℝ)) (𝓝 f) := by simpa only [one_mul] using bias_limit f 1
    filter_upwards [self_mem_nhdsWithin,ht.eventually (h.sector.near hi),ht.eventually (hk.near h.sole hi),
      ht.eventually (h.sole.near hl)] with d hd hh hk hs
    have hz := (hr.biased d).base
    apply hh.thin (hs hz) _ (hk hz)
    rw [bias_tr,h₀,zero_add];exact (mul_pos two_pos hd).le
  have hh := weak_birth hr.base h₀ h.sole.2.1 (t:=2) (by linarith only [he])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)
  obtain ⟨d,hd,hn,⟨hs,he⟩,⟨_,he'⟩,G,hG,hsub⟩ :=
    (eventually_mem_nhdsWithin.and (hm.and (((bias_limit f 1).eventually hv).and
      (((bias_limit f 2).eventually hv).and hh)))).exists
  rw [one_mul] at hs he
  have ha : Advance f f := ⟨fun _ => (wedge_fixed _).ge,fun _ h => h⟩
  exact ha.two hK hd (periodic_guard (hr.biased _) he' hG.1.1.1 hG.1.2.2)
    (RegularRim.of_orbit hG.1.1.1) hsub hr (by rw [bias_tr,h₀,zero_add];exact mul_pos two_pos hd) he hs hn

namespace Base
variable {P : Base}
def Chosen (P : Base) (f : Coeff) := Hopf.approaches f P.W
theorem Valid.matched (v : P.Valid) (hd : P.d<0) : P.Pure := by
  have hf := v.negative hd.le
  exact ⟨v,v.enter.matched (SecWeak.origin ..).2.1 (P.value.trans_lt hf) (v.gap.falls (neg_pos.mpr hd)),hf⟩
theorem Valid.falling_gap (v : P.Valid) (hd : P.d≤0) : P.d<P.h := by
  have hr := v.zero;have hm := v.middle
  unfold cubic at hr;unfold w k at hm
  linarith only [hr,mul_lt_mul_of_pos_right hm v.pos,pow_pos v.pos 3,mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg P.z)]

end Base
end Chambers.Sct

namespace Chambers.Sct.RawBase
variable {r s : RawBase} {p : Wall} {f : Coeff} {a b : ℝ}
def thin (p : Wall) := 0<p.1 ∧ p.2.2<0 ∧ p.2.2<p.2.1
structure Matched (r : RawBase) : Prop where
  well : thin (face r)
  gap : SecWeak.Gap r.1.1 r.1.2 (-r.2.1)
  first : SecWeak.ell r.1.1 r.1.2 r.2.1 r.2.2<0
  off : ∃ x> (0:ℝ), r.poly x<0

theorem matched {P : Base} (h : P.Valid) (hd : P.d<0) (hf : P.first<0) : Matched P.1 := by
  obtain ⟨x,hx,hv⟩ := ((eventually_mem_nhdsWithin (s:=Ioi P.z)).and h.root.both.2).exists
  exact ⟨⟨h.gap.bpos,hd,h.falling_gap hd.le⟩,h.gap,hf,_,h.pos.trans hx,hv⟩

theorem Matched.root (h : r.Matched) : r.root r.pick ∧ 0<r.pick := by
  obtain ⟨x,hx,he⟩ := h.off
  have hz : 0<r.poly 0 := by
    simpa [poly,embed,Base.cubic,Base.h,Base.d,face] using sub_pos.mpr h.well.2.2
  obtain ⟨z,hz,h⟩ := descend hx hz he
  rw [h.picked]
  exact ⟨h,hz.1⟩

theorem Matched.valid (h : r.Matched) : r.lift.Valid := h.root.1.valid h.root.2 h.gap
theorem Matched.pure (h : r.Matched) : r.lift.Pure := h.valid.matched h.well.2.1

theorem Matched.grows {p : Wall} {a b : ℝ} (h : (board a p).Matched) (he : a≤b) :
    (board b p).Matched := by
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨hA,hG⟩,hf,x,hx,hi⟩ := h
  change 0<p.1 at h₁
  change p.2.2<p.2.1 at h₃
  refine ⟨⟨h₁,h₂,h₃⟩,⟨hA.trans_le he,?_⟩,?_,x,hx,?_⟩
  · unfold board at hG ⊢
    linarith only [hG,mul_le_mul_of_nonneg_right he h₁.le]
  · unfold board SecWeak.ell at hf ⊢
    linarith only [hf,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h₃.le)]
  unfold poly embed board Base.cubic Base.a Base.b Base.h Base.d at hi ⊢
  linarith only [hi,mul_le_mul_of_nonneg_right he hx.le]

theorem thin.height {p : Wall} (h : thin p) : (board (height p) p).Matched := by
  let a := RawBase.height p
  have hh : max 0 (max (p.2.1^2/(4*p.1)) (max ((3*p.1*p.2.2-(2*p.1-1)*p.2.1)/(p.2.1-p.2.2))
    (2+p.1+p.2.1-2*p.2.2)))<a := lt_one_add _
  rw [max_lt_iff,max_lt_iff,max_lt_iff] at hh
  have hv := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) h.1)).mp hh.2.1
  have hu := (div_lt_iff₀ (sub_pos.mpr h.2.2)).mp hh.2.2.1
  change (board a p).Matched
  refine ⟨h,⟨hh.1,?_⟩,?_,1,one_pos,?_⟩
  · unfold board;linarith only [hv]
  · unfold board SecWeak.ell;linarith only [hu]
  unfold board poly embed Base.cubic Base.a Base.b Base.h Base.d
  linarith only [hh.2.2.2]

theorem thin.cont {p : Wall} (h : thin p) : ContinuousAt RawBase.height p := by
  have hh : 4*p.1≠0 := mul_ne_zero (by norm_num) h.1.ne'
  have hv := (sub_pos.mpr h.2.2).ne'
  unfold RawBase.height;fun_prop (disch:=assumption)

theorem thin_connected : IsPreconnected {p : Wall | thin p} := by
  apply Convex.isPreconnected
  intro p hp q hq a b ha hb hab
  have pos (x y : ℝ) (hx : 0<x) (hy : 0<y) : 0<a*x+b*y := by
    rcases ha.eq_or_lt with rfl|ha
    · have : b=1 := by linarith only [hab]
      simpa [this] using hy
    exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)
  refine ⟨pos _ _ hp.1 hq.1,?_,?_⟩
  · change a*p.2.2+b*q.2.2<0
    linarith only [pos _ _ (neg_pos.mpr hp.2.1) (neg_pos.mpr hq.2.1)]
  change a*p.2.2+b*q.2.2<a*p.2.1+b*q.2.1
  linarith only [pos _ _ (sub_pos.mpr hp.2.2) (sub_pos.mpr hq.2.2)]

theorem Matched.transfer {W : Set RawBase} (hw : IsPreconnected W) (hu : ∀ r∈W, Matched r)
    (hr : r∈W) (hs : s∈W) : r.lift.Chosen f ↔ s.lift.Chosen f := by
  have hc : ContinuousOn lift W := fun _ h => (hu _ h).root.1.contLift.continuousWithinAt
  let g := fun r : RawBase => r.lift.W
  have he : ContinuousOn g W := Base.contW.comp_continuousOn hc
  have hp := hw.image _ he
  have hk : ∀ x∈g '' W, vel x 0=0 ∧ tr x 0=0 ∧ Hopf.available x := by
    rintro _ ⟨u,hu',rfl⟩;have h := (hu _ hu').pure
    exact ⟨h.2.1.zero,h.2.1.trace,h.available⟩
  have h₁ := mem_image_of_mem g hr
  have h₂ := mem_image_of_mem g hs
  exact ⟨fun hg => Hopf.approaches.wall hg hp hk h₁ h₂,fun hg => Hopf.approaches.wall hg hp hk h₂ h₁⟩

theorem Matched.rise (hr : Matched (board a p)) (hab : a≤b) :
    (board a p).lift.Chosen f ↔ (board b p).lift.Chosen f := by
  let g := fun a => board a p
  have hc : Continuous g := by unfold g board;fun_prop
  apply Matched.transfer (isPreconnected_Icc.image _ hc.continuousOn) _
    (mem_image_of_mem g (left_mem_Icc.mpr hab)) (mem_image_of_mem g (right_mem_Icc.mpr hab))
  rintro _ ⟨c,hc,rfl⟩;exact hr.grows hc.1

theorem Matched.same (hr : r.Matched) (hs : s.Matched) :
    r.lift.Chosen f ↔ s.lift.Chosen f := by
  let a := max r.1.1 s.1.1
  let g := fun p => board (max a (height p)) p
  have h₁ : r.lift.Chosen f ↔ (g r.face).lift.Chosen f :=
    Matched.rise (p:=r.face) (a:=r.1.1) hr ((le_max_left ..).trans (le_max_left ..))
  have h₂ : s.lift.Chosen f ↔ (g s.face).lift.Chosen f :=
    Matched.rise (p:=s.face) (a:=s.1.1) hs ((le_max_right ..).trans (le_max_left ..))
  rw [h₁,h₂]
  have hc : ContinuousOn g {p | thin p} := by
    intro p hp
    have hv := thin.cont hp
    apply ContinuousAt.continuousWithinAt
    unfold g board;fun_prop
  apply Matched.transfer (thin_connected.image _ hc) _
    (mem_image_of_mem _ hr.well) (mem_image_of_mem _ hs.well)
  rintro _ ⟨p,hp,rfl⟩
  exact (thin.height hp).grows (le_max_right ..)

end Chambers.Sct.RawBase

namespace Chambers.Sct.Base
variable {P Q : Base} {f g : Coeff}

theorem Valid.same_negative (h : P.Valid) (hd : P.d<0) (hf : P.first<0)
    (k : Q.Valid) (kd : Q.d<0) (kf : Q.first<0) : P.Chosen f ↔ Q.Chosen f := by
  have ht := (RawBase.matched h hd hf).same (f:=f) (RawBase.matched k kd kf)
  rwa [h.lift,k.lift] at ht



def negativeAccess (f : Coeff) := ∃ P : Base, P.Valid ∧ P.d<0 ∧ P.Chosen f

theorem negativeAccess.unique (h : negativeAccess f) (k : negativeAccess g) : JoinedIn U f g := by
  obtain ⟨P,h,hd,hh⟩ := h
  obtain ⟨Q,k,kd,kk⟩ := k
  have ha := (h.same_negative hd (h.negative hd.le) k kd (k.negative kd.le)).mp hh
  exact Hopf.approaches.unique ha kk (SecWeak.origin ..).1 (SecWeak.origin ..).2.1

end Chambers.Sct.Base
