import SkiesMiddleLipSide261

/-! Lift a path of weak parameters carrying double nests.
The strict-source witnesses can be chosen locally. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {w z : Data} {f g : Coeff} {s t : ℝ} {F : ℝ→Data}
def Carries (w : Data) (f : Coeff) := ∃t,Double (atRate w t) ∧ JoinedIn U f (atRate w t).f
theorem double_hold (h : Double w) : Carries w w.f := by
  refine ⟨rate w,?_⟩;rw [rt_self];exact ⟨h,JoinedIn.refl h.regular⟩
theorem Works.hold (h : Works w) : ∃f,Carries w f :=
  ⟨_,_,h.choose_spec,JoinedIn.refl h.choose_spec.regular⟩
theorem Carries.join (h : Carries w f) (k : Carries w g) : JoinedIn U f g := by
  obtain ⟨s,hs,hh⟩ := h
  obtain ⟨t,ht,hg⟩ := k
  have hb := ht.fiber (t:=s) (by rwa [reset])
  rw [reset] at hb
  exact hh.trans (hb.trans hg.symm)
theorem Carries.prepend (h : Carries w g) (k : JoinedIn U f g) : Carries w f :=
  ⟨h.choose,h.choose_spec.1,k.trans h.choose_spec.2⟩
theorem Carries.rate_iff (w : Data) (s : ℝ) : Carries (atRate w s) f↔Carries w f := by
  simp only [Carries,reset]
theorem smooth_fix (h : Data.Smooth F t) (s : ℝ) : Data.Smooth (fun u=>atRate (F u) s) t := by
  refine ⟨h.k,h.A,h.B,h.C,h.v,?_⟩
  obtain ⟨hk,hA,hB,hC,hv,hd⟩ := h
  unfold atRate rate Data.skew Data.U₁ Data.N;fun_prop
theorem smooth_q (h : Data.Smooth F t) (hr : (F t).Roots) : ContinuousAt (fun t=>(F t).q) t := by
  simp only [Data.zenith];exact h.C.neg.prodMk (continuousAt_const.div h.C hr.hC.ne')
theorem joined_close (h : f∈U) : ∀ᶠ g in 𝓝 f,JoinedIn U f g := by
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (open_U.mem_nhds h)
  have hs := Metric.mem_ball_self (x:=f) hr
  filter_upwards [Metric.ball_mem_nhds f hr] with g hg
  exact (((convex_ball f r).isPathConnected ⟨_,hs⟩).joinedIn f hs g hg).mono hB

theorem Double.kept (h : Double (F t)) (hh : Data.Smooth F t) :
    ∀ᶠ u in 𝓝 t,(F u).Roots→0<test (F u)→ Double (F u) ∧ JoinedIn U (F t).f (F u).f := by
  have hg : ContinuousAt (fun u=>(F u).f) t := (hh.ct h.h).fst
  have hm := smooth_q hh h.h
  have ht : ContinuousAt (fun u=>tr (F u).f (F u).q) t :=
    (show Continuous (fun q : Coeff × Plane=>tr q.1 q.2) by unfold tr;fun_prop).continuousAt.comp
      (f:=fun u=>((F u).f,(F u).q)) (hg.prodMk hm)
  have hd : ContinuousAt (fun u=>det (F u).f (F u).q) t :=
    (show Continuous (fun q : Coeff × Plane=>det q.1 q.2) by unfold det;fun_prop).continuousAt.comp
      (f:=fun u=>((F u).f,(F u).q)) (hg.prodMk hm)
  filter_upwards [ht.eventually_const_lt h.ht,(ht.pow 2).eventually_lt (continuousAt_const.mul hd) h.focus,
    hg.eventually (joined_close h.regular)] with u hp hf hj hr hu
  have he : (field (F u).f).cycles.encard=2 := (count_eq hj).symm.trans (congrArg Prod.fst h.counted)
  obtain ⟨I,J,hI,hJ,hn⟩ := one_lt_encard_iff.mp (show 1<(field (F u).f).cycles.encard by rw [he];norm_num)
  exact ⟨.of_pair hr hp hu ⟨I,J,hI.1,wraps hr hf I hI.1,hJ.1,wraps hr hf J hJ.1,hn⟩,hj⟩
theorem Carries.kept (h : Carries (F t) f) (hh : Data.Smooth F t) :
    ∀ᶠ u in 𝓝 t,Works (F u) → Carries (F u) f := by
  obtain ⟨s,hs,hj⟩ := h
  filter_upwards [hs.kept (F:=fun u=>atRate (F u) s) (smooth_fix hh s)] with u hu hw
  have hr := hw.choose_spec.h
  have ht : (F u).Roots := ⟨hr.k,hr.hA,hr.hB,hr.hC,hr.v⟩
  obtain ⟨hp,hB⟩ := hu (at_roots ht s) hw.choose_spec.hu
  exact ⟨s,hp,hj.trans hB⟩
theorem carry_arc (hst : s≤t) (hm : ∀u∈Icc s t,Data.Smooth F u)
    (hv : ∀u∈Icc s t,Works (F u)) : Carries (F s) f↔Carries (F t) f := by
  let W := Icc s t
  let : PreconnectedSpace W := Subtype.preconnectedSpace isPreconnected_Icc
  let c := fun x : W=>Carries (F x.1) f
  have he : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq c).mpr
    intro x
    obtain ⟨g,hg⟩ := (hv x x.2).hold
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (hg.kept (hm _ x.2))] with y hy
    have hh := hy (hv _ y.2)
    exact propext ⟨fun h=>hg.prepend (h.join hh),fun h=>hh.prepend (h.join hg)⟩
  exact iff_of_eq (he.apply_eq_of_preconnectedSpace ⟨s,le_rfl,hst⟩ ⟨t,hst,le_rfl⟩)
end Chambers.Skies.Median