import SecDownBlock261
import SecCorner261

/-! First exit on the side of decreasing saddle trace.
The affine gap and the angular count both survive up
to the exit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Down
open Node Node.Elliptic Chambers.Affine Wheel Resonant
variable {P : Base} {s t : ℝ} {f g : Coeff}

def R (f : Coeff) := (Angle.view f).model
def rate (f : Coeff) := (Angle.view f).atTime

structure Domain (f : Coeff) : Prop where
  focus : 0<Resonant.clear f
  regular : 0<Angle.D f
  slope : Angle.K f<0
  attract : (R f).first<0

theorem contR (h : Resonant f) (hd : 0<Angle.D f) : ContinuousAt R f :=
  (h.slice hd).cont.comp (Angle.cont h.known).1

theorem contRate (h : Resonant f) (hd : 0<Angle.D f) : ContinuousAt rate f :=
  (h.slice hd).angle_cont.comp (Angle.cont h.known).1

theorem contK (h : Resonant f) : ContinuousAt Angle.K f :=
  Slice.pace_cont.continuousAt.comp (Angle.cont h.known).1

theorem Domain.near (h : Domain f) (hf : Resonant f) : ∀ᶠ g in 𝓝 f, Domain g := by
  filter_upwards [cont_clear.continuousAt.eventually_const_lt h.focus,
    (Angle.cont hf.known).2.eventually_const_lt h.regular,(contK hf).eventually_lt_const h.slope,
    (Base.cont_first.continuousAt.comp (contR hf h.regular)).eventually_lt_const h.attract]
    with g h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem initial (w : P.Valid) (hs : s∈w.path.interval) (he : tr (P.F s) (peg 1)=0)
    (hd : 0<P.d) (hc : P.Carry f) :
    Resonant (P.F s) ∧ Domain (P.F s) ∧ R (P.F s)=P := by
  obtain ⟨hr,hδ,hv⟩ := w.cross hs he
  have hu : R (P.F s)=P := by unfold R;rw [hv,w.invert ⟨hs.1.le,hs.2⟩]
  have hk := hr.project hδ
  have h₁ : 0<(R (P.F s)).d := hu.symm ▸ hd
  unfold R at h₁
  rw [hk.2.2.2.1] at h₁
  have hp : Angle.K (P.F s)<0 := neg_of_mul_pos_right h₁ (neg_nonpos.mpr hk.2.2.2.2.le)
  have hh : 0<Resonant.clear (P.F s) := by
    unfold Resonant.clear;rw [P.test]
    nlinarith only [P.scale hs.2,mul_nonneg hs.1.le P.positive]
  exact ⟨hr,⟨hh,hδ,hp,by rw [hu];exact hc.ready.negative hd⟩,hu⟩

structure Exit (f : Coeff) (t : ℝ) : Prop where
  pos : 0<t
  inside : ∀ u∈Ico 0 t,Domain (Resonant.F f u)
  endpt : ¬Domain (Resonant.F f t)
  regular : 0<Angle.D (Resonant.F f t)
  closed : Resonant (Resonant.F f t)
  slope : Angle.K (Resonant.F f t)≤0
  first : (R (Resonant.F f t)).first≤0

theorem Domain.exit (h : Domain f) (hf : Resonant f) : ∃ t, Exit f t := by
  let F := Resonant.F f
  have hc := Resonant.cont f
  obtain ⟨u,hu,hu'⟩ := hf.terminates
  let S:= {t | Domain (F t)}
  have h₀ : 0∈S := by change Domain (Resonant.F f 0);rwa [Resonant.begin]
  have h₁ : u∉S := fun hh => hu'.not_ge hh.focus.le
  have hs : ∀ t∈Icc 0 u,t∈S → S∈𝓝 t := by
    intro t ht hh
    exact (hc.tendsto t).eventually (hh.near (hf.stay ht.1 hh.focus.le))
  obtain ⟨t,ht,hm,h⟩ := Base.reaches_boundary hu.le h₀ h₁ hs
  have he : ∀ᶠ u in 𝓝[<] t,Domain (F u) := by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
    exact h ⟨hu.1.le,hu.2⟩
  have hlim : Tendsto F (𝓝[<] t) (𝓝 (F t)) := (hc.tendsto t).mono_left nhdsWithin_le_nhds
  have hi : 0≤Resonant.clear (F t) := ge_of_tendsto ((cont_clear.tendsto _).comp hlim) (he.mono fun _ h => h.focus.le)
  have hr := hf.stay ht.1.le hi
  have hD : 0≤Angle.D (F t) := ge_of_tendsto ((Angle.cont hr.known).2.tendsto.comp hlim) (he.mono fun _ h => h.regular.le)
  have hk : Angle.K (F t)≤0 := le_of_tendsto ((contK hr).tendsto.comp hlim) (he.mono fun _ h => h.slope.le)
  have hd : 0<Angle.D (F t) := hD.lt_of_ne fun hh => hk.not_gt (hr.collision hh.symm)
  have he : (R (F t)).first≤0 := le_of_tendsto
    ((Base.cont_first.continuousAt.comp (contR hr hd)).tendsto.comp hlim) (he.mono fun _ h => h.attract.le)
  exact ⟨t,ht.1,h,hm,hd,hr,hk,he⟩

end Chambers.SecPair.Down
