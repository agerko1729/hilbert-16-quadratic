import DuplexColor261

/-! Local constancy by continuation of both simple zeros. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Color
open Chambers.Affine
open Zeros (sources)
variable {f g : Coeff} {p q : Plane}

def shade (f : Coeff) := candidate f ∧ ∃ p∈sources f, ∃ q∈sources f,p≠q ∧ mark f p q<0

theorem read (h : candidate f) (hp : p∈sources f) (hq : q∈sources f) (hn : p≠q) :
    shade f ↔ mark f p q<0 := by
  constructor
  · rintro ⟨_,x,hx,y,hy,hv,hs⟩
    rwa [same h.2.1 hp hq hn hx hy hv] at hs
  exact fun hh => ⟨h,p,hp,q,hq,hn,hh⟩

theorem branch (hu : f∈U) (hp : p∈sources f) :
    ∃ b : Coeff → Plane,b f=p ∧ ContinuousAt b f ∧ ∀ᶠ g in 𝓝 f,b g∈sources g := by
  obtain ⟨b,hb,hv⟩ := Zeros.exists_bijections (regular_of_mem hu) (simple_of_mem hu)
  have he := hb p hp.1
  refine ⟨b p,he.start,he.continuous,?_⟩
  have ht := (continuousAt_id.prodMk he.continuous).tendsto
  rw [he.start] at ht
  filter_upwards [hv,ht.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt hp.2.2),
    ht.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt hp.2.1)] with g hg ht hd
  exact ⟨hg.1 hp.1,hd,ht⟩

theorem constant : IsLocallyConstant (fun u : ↥U => shade u.val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro u
  by_cases h : candidate u.val
  swap
  · filter_upwards [candidate_near u] with v hv
    apply propext
    exact iff_of_false (fun h' => h (hv.1 h'.1)) (fun h' => h h'.1)
  obtain ⟨p,q,hn,hpq⟩ := ncard_eq_two.mp h.2.1
  have hp : p∈sources u.val := by simp [hpq]
  have hq : q∈sources u.val := by simp [hpq]
  obtain ⟨P,hP,hPc,hP'⟩ := branch u.2 hp
  obtain ⟨Q,hQ,hQc,hQ'⟩ := branch u.2 hq
  have ht : ContinuousAt (fun f => mark f (P f) (Q f)) u.val := by
    have ha : Continuous (fun x : Coeff × Plane => hom x.1 x.2 0) := by unfold hom;fun_prop
    have hb : Continuous (fun x : Coeff × Plane => ang x.1 x.2) := by unfold ang hom;fun_prop
    exact hb.continuousAt.comp (continuousAt_id.prodMk (ha.continuousAt.comp (continuousAt_id.prodMk (hQc.sub hPc))))
  have hv : ∀ᶠ f in 𝓝 u.val,mark f (P f) (Q f)<0 ↔ mark u.val p q<0 := by
    rcases lt_or_gt_of_ne (h.nozero u.2 hp hq hn) with ht'|ht'
    · exact (ht.eventually_lt_const (by simpa only [hP,hQ] using ht')).mono fun _ hh => iff_of_true hh ht'
    exact (ht.eventually_const_lt (by simpa only [hP,hQ] using ht')).mono fun _ hh => iff_of_false hh.not_gt ht'.not_gt
  have hd : ∀ᶠ f in 𝓝 u.val,P f≠Q f := by
    have he := (hPc.sub hQc).tendsto.eventually (eventually_ne_nhds
      (show P u.val - Q u.val ≠0 by rw [hP,hQ];exact sub_ne_zero.mpr hn))
    exact he.mono (fun _ h => sub_ne_zero.mp h)
  have hu := continuous_subtype_val.tendsto u
  filter_upwards [candidate_near u,hu.eventually hP',hu.eventually hQ',hu.eventually hd,hu.eventually hv] with v hh hP hQ hd hv
  apply propext
  rw [read (hh.2 h) hP hQ hd,read h hp hq hn]
  exact hv

theorem respects {u v : ↥U} (h : ConnectedComponents.mk u=ConnectedComponents.mk v) :
    shade u.val ↔ shade v.val :=
  iff_of_eq (constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent)
end Chambers.Twin.Color