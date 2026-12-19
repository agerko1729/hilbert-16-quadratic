import SkiesCoastSegment261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {u t s:ℝ}
theorem Twins.within (h:Twins w) (hv:Twins (atRate w t)) (hp:0<t/rate w) (ha:t/rate w≤1):
    JoinedIn U (atRate w t).f w.f:=by
  let r:=t/rate w
  have he:route w r=atRate w t:=by rw [route,div_mul_cancel₀ _ (left_ne_zero_of_mul h.ht.ne')]
  have hu:JoinedIn (Icc r 1) r 1:=
    ((convex_Icc r 1:Convex ℝ _).isPathConnected ⟨r,le_rfl,ha⟩).joinedIn r ⟨le_rfl,ha⟩ 1 ⟨ha,le_rfl⟩
  have hc:Continuous (fun u=>(route w u).f):=(continuous_rate h.h).comp (continuous_id.mul continuous_const)
  have hh:=hu.map hc.continuousOn
  rw [route_full,he] at hh
  apply hh.mono
  rintro _ ⟨u,hu,rfl⟩
  exact h.segment ⟨hp,ha⟩ (he.symm ▸ hv) hu
def Candidate (d:ℝ) (w:Data):=Twins w ∧ 0<d*rate w
theorem Candidate.fiber (h:Candidate s w) (hv:Candidate s (atRate w t)):JoinedIn U (atRate w t).f w.f:=by
  have ha:=hv.2;rw [rt] at ha
  have hh:0<t*rate w:=by
    apply pos_of_mul_pos_left _ (sq_nonneg s)
    nlinarith only [mul_pos ha h.2]
  have hp:0<t/rate w:=div_pos_iff.mpr (mul_pos_iff.mp hh)
  rcases le_total (t/rate w) 1 with hl|hl
  · exact h.1.within hv.1 hp hl
  have hg:Twins (atRate (atRate w t) (rate w)):=by rw [reset,rt_self];exact h.1
  have hm:rate w/rate (atRate w t)=(t/rate w)⁻¹:=by rw [rt,inv_div]
  have hj:=hv.1.within hg (by rw [hm];exact inv_pos.mpr hp) (by rw [hm];exact inv_le_one_of_one_le₀ hl)
  rw [reset,rt_self] at hj
  exact hj.symm

variable {d:ℝ} {f g:Coeff} {F:ℝ→Data}
def Possible (d:ℝ) (w:Data):=∃t,Candidate d (atRate w t)
def Holds (d:ℝ) (w:Data) (f:Coeff):=∃t,Candidate d (atRate w t) ∧ JoinedIn U f (atRate w t).f
theorem Candidate.holds (h:Candidate d w):Holds d w w.f:=by
  refine ⟨rate w,?_⟩;rw [rt_self];exact ⟨h,JoinedIn.refl h.1.regular⟩
theorem Possible.hold (h:Possible d w):∃f,Holds d w f:=
  ⟨_,_,h.choose_spec,JoinedIn.refl h.choose_spec.1.regular⟩
theorem Holds.join (h : Holds d w f) (k : Holds d w g) : JoinedIn U f g := by
  obtain ⟨s,hs,hh⟩ := h
  obtain ⟨t,ht,hg⟩ := k
  have hb := ht.fiber (t:=s) (by rwa [reset])
  rw [reset] at hb
  exact hh.trans (hb.trans hg.symm)
theorem Holds.prepend (h : Holds d w g) (k : JoinedIn U f g) : Holds d w f :=
  ⟨h.choose,h.choose_spec.1,k.trans h.choose_spec.2⟩
theorem Holds.rate_iff (w : Data) (s : ℝ) : Holds d (atRate w s) f↔Holds d w f := by
  simp only [Holds,reset]

theorem Holds.kept (h:Holds d (F t) f) (hh:Data.Smooth F t):
    ∀ᶠ u in 𝓝 t,Possible d (F u) → Holds d (F u) f:=by
  obtain ⟨s,hs,hj⟩:=h
  have hr:=smooth_fix hh s
  have hv:∀ᶠ u in 𝓝 t,JoinedIn U (atRate (F t) s).f (atRate (F u) s).f:=
    (hr.ct hs.1.h).fst.eventually (joined_close hs.1.regular)
  filter_upwards [hs.1.near hr rfl,hv] with u hu hg hw
  have hb:=hw.choose_spec.1.h
  have ha:(F u).Roots:=⟨hb.k,hb.hA,hb.hB,hb.hC,hb.v⟩
  exact ⟨s,⟨hu (at_roots ha s),by simpa only [rt] using hs.2⟩,hj.trans hg⟩
theorem hold_path (hst : s≤t) (hm : ∀u∈Icc s t,Data.Smooth F u)
    (hv : ∀u∈Icc s t,Possible d (F u)) : Holds d (F s) f↔Holds d (F t) f := by
  let W := Icc s t
  let : PreconnectedSpace W := Subtype.preconnectedSpace isPreconnected_Icc
  let c := fun x : W=>Holds d (F x.1) f
  have he : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq c).mpr
    intro x
    obtain ⟨g,hg⟩ := (hv x x.2).hold
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (hg.kept (hm _ x.2))] with y hy
    have hh := hy (hv _ y.2)
    exact propext ⟨fun h=>hg.prepend (h.join hh),fun h=>hh.prepend (h.join hg)⟩
  exact iff_of_eq (he.apply_eq_of_preconnectedSpace ⟨s,le_rfl,hst⟩ ⟨t,hst,le_rfl⟩)
end Chambers.Skies.Median.Coast