import SctAim261

/-! Projection along the limiting shear. Different sufficiently
    small strict rotations select the same component. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
variable {P Q : Base} {e r : ℝ} {f g : Coeff}

def Works (P : Base) (e : ℝ) := ∃ w : P.Aim e, w.path.Works
def Keeps (P : Base) (e : ℝ) (f : Coeff) := ∃ w : P.Aim e, w.path.Chooses f
def Carries (P : Base) (f : Coeff) := ∀ᶠ e in 𝓝[>] (0:ℝ), P.Keeps e f
def Supported (P : Base) :=
  P.Valid ∧ ∀ᶠ x : Base×ℝ in 𝓝 (P,0), x.1.Valid → 0<x.2 → x.1.Works x.2

theorem Keeps.prepend (h : P.Keeps e g) (hj : JoinedIn U f g) : P.Keeps e f :=
  ⟨h.choose,h.choose_spec.prepend hj⟩

theorem Keeps.unique (h : P.Keeps e f) (k : P.Keeps e g) : JoinedIn U f g :=
  h.choose_spec.unique k.choose_spec

theorem Keeps.near (h : P.Keeps e f) :
    ∀ᶠ x : Base×ℝ in 𝓝 (P,e), x.1.Aim x.2 → x.1.Keeps x.2 f := by
  obtain ⟨w,t,ht,hf⟩ := h
  have hv : t<pair (P,e) := ht.valid.2
  have hg := (cont_trial t).tendsto (P,e)
  filter_upwards [(cont_pair w.valid).eventually_const_lt hv,hg.eventually hf.near,
    hg.eventually ht.double.near] with x hu ha hb v
  exact ⟨v,t,Route.ok_of_bands ⟨ht.valid.1,hu⟩ (hb (x.1.origin x.2 t)),ha⟩

theorem Works.select (h : P.Works e) : ∃ f, P.Keeps e f := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨f,hf⟩ := hw.chooses
  exact ⟨f,w,hf⟩

theorem Keeps.fill (h : P.Keeps e f) (he : e∈Ioo 0 r) (hv : ∀ t∈Ioo 0 r, P.Works t) :
    ∀ t∈Ioo 0 r, P.Keeps t f := by
  let : PreconnectedSpace (Ioo 0 r) := Subtype.preconnectedSpace isPreconnected_Ioo
  let a := fun x : Ioo 0 r => P.Keeps x f
  have hc : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq a).mpr
    intro x
    obtain ⟨b,hb⟩ := (hv _ x.2).select
    have hh : Continuous (fun y : Ioo 0 r => (P,y.1)) := by fun_prop
    filter_upwards [(hh.tendsto x).eventually hb.near] with y hy
    have hy := hy (hv _ y.2).choose
    exact propext ⟨fun h => hb.prepend (h.unique hy),fun h => hy.prepend (h.unique hb)⟩
  exact fun t ht => (hc.apply_eq_of_preconnectedSpace ⟨e,he⟩ ⟨t,ht⟩).mp h

theorem Keeps.carries (h : P.Keeps e f) (he : e∈Ioo 0 r) (hv : ∀ t∈Ioo 0 r, P.Works t) :
    P.Carries f :=
  (show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 r from Ioo_mem_nhdsGT (he.1.trans he.2)).mono (h.fill he hv)

theorem Carries.prepend (h : P.Carries g) (hj : JoinedIn U f g) : P.Carries f :=
  h.mono fun _ hh => hh.prepend hj

theorem Carries.unique (h : P.Carries f) (k : P.Carries g) : JoinedIn U f g := by
  obtain ⟨e,h,k⟩ := (h.and k).exists
  exact h.unique k

theorem Supported.uniform (h : P.Supported) :
    ∃ r> (0:ℝ), ∀ᶠ Q in 𝓝 P, Q.Valid → ∀ t∈Ioo 0 r, Q.Works t := by
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp h.2
  obtain ⟨l,r,hr,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  refine ⟨r,hr.2,?_⟩
  filter_upwards [hV] with Q hQ hq t ht
  exact h (show (Q,t)∈V×ˢW from ⟨hQ,he ⟨hr.1.trans ht.1,ht.2⟩⟩) hq ht.1

theorem Supported.select (h : P.Supported) : ∃ f, P.Carries f := by
  obtain ⟨r,hr,hh⟩ := h.uniform
  have hv := hh.self_of_nhds h.1
  obtain ⟨t,ht,hu⟩ := exists_between hr
  obtain ⟨f,hf⟩ := (hv t ⟨ht,hu⟩).select
  exact ⟨f,hf.carries ⟨ht,hu⟩ hv⟩

theorem Carries.near (h : P.Carries f) (hv : P.Supported) :
    ∀ᶠ Q in 𝓝 P, Q.Valid → Q.Carries f := by
  obtain ⟨r,hr,hx⟩ := hv.uniform
  obtain ⟨e,he,hh⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), e∈Ioo 0 r from Ioo_mem_nhdsGT hr).and h).exists
  have ht : Continuous (fun Q : Base => (Q,e)) := by fun_prop
  filter_upwards [hx,(ht.tendsto P).eventually hh.near] with Q hu hy hw
  exact (hy (hu hw e he).choose).carries he (hu hw)

theorem Carries.transfer (h : P.Carries f) {W : Set Base}
    (hw : IsPreconnected W) (hh : ∀ x∈W, x.Supported) (hx : P∈W) (hy : Q∈W) :
    Q.Carries f := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hw
  let a := fun x : W => x.1.Carries f
  have he : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq a).mpr
    intro x
    obtain ⟨b,hb⟩ := (hh x x.2).select
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (hb.near (hh x x.2))] with y hy
    have hy := hy (hh y y.2).1
    exact propext ⟨fun hh => hb.prepend (hh.unique hy),fun hh => hy.prepend (hh.unique hb)⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨P,hx⟩ ⟨Q,hy⟩).mp h

end Chambers.Sct.Base
