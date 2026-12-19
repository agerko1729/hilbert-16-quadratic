import SkiesJetPoles261

/-! Uniformly bounded radial guards in an angular sector.
The cut eigenlines force angular speed at large negative
abscissa. Tilting the axial coordinate by the slope makes
its derivative strictly positive there. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Compact
open Chambers.Affine Wheel Sct Sct.Cut
variable {P Q:Base} {v:Plane}
structure Gap (P:Base):Prop where
  pos:0<P.a
  left:∀x≤Cut.lo P,P.cubic x<0
  right:∀x,Cut.hi P≤x → 0<P.cubic x
def obey (P:Base) (s:ℝ):= -1≤Cut.lo P*s ∧ -1≤Cut.hi P*s
def speed (P:Base) (x s:ℝ):=hom P.W (2*x-1,s) x
def testR (P:Base) (e x s:ℝ):= -(speed P x s).2-(s+e)*(speed P x s).1
theorem good (h:Gap P) {s:ℝ} (hs:obey P s):0<testR P 0 0 s:=by
  have hd (he:s≠0):testR P 0 0 s= -s^3*P.cubic (-1/s):=by
    simp [testR,speed,hom,Base.cubic,Base.W,SecWeak.S];field_simp;ring
  rcases lt_trichotomy s 0 with he|rfl|he
  · rw [hd he.ne];apply mul_pos
    · nlinarith only [mul_neg_of_neg_of_pos he (sq_pos_of_neg he)]
    exact h.right _ ((le_div_iff_of_neg he).mpr hs.2)
  · simp [testR,speed,hom,Base.W,SecWeak.S]
  rw [hd he.ne'];exact mul_pos_of_neg_of_neg (neg_neg_of_pos (pow_pos he _))
    (h.left _ ((div_le_iff₀ he).mpr hs.1))
theorem estimate (h:Gap P) : ∃M>0,∀ᶠ Q in 𝓝 P,∀s,obey Q s → s∈Icc (-M) M:=by
  obtain ⟨_,_,hl,hr,_⟩:=colors h.pos
  let M:=max (2/(-Cut.lo P)) (2/Cut.hi P)
  have hs:=neg_pos.mpr hl
  have hm:0<M:=(div_pos (by norm_num) hs).trans_le (le_max_left ..)
  have hg : 1< -(Cut.lo P)*M:=by
    have he:2≤M*(-Cut.lo P):=(div_le_iff₀ hs).mp (le_max_left ..)
    linarith only [he]
  have ht : 1<Cut.hi P*M:=by
    have he:2≤M*Cut.hi P:=(div_le_iff₀ hr).mp (le_max_right ..)
    linarith only [he]
  refine ⟨M,hm,?_⟩
  filter_upwards [(cont_lo.neg.mul continuous_const).continuousAt.eventually_const_lt hg,
    (cont_hi.mul continuous_const).continuousAt.eventually_const_lt ht,
    cont_lo.continuousAt.eventually_lt_const hl,cont_hi.continuousAt.eventually_const_lt hr] with Q h₁ h₂ h₃ h₄ x hx
  change 1< -(Cut.lo Q)*M at h₁
  change 1<Cut.hi Q*M at h₂
  constructor
  · apply le_of_mul_le_mul_left _ h₄;linarith only [h₂,hx.2]
  apply le_of_mul_le_mul_left _ (neg_pos.mpr h₃);linarith only [h₁,hx.1]
theorem choice (h:Gap P) : ∃M e t:ℝ,0<M ∧ 0<e ∧ 0<t ∧ ∀ᶠ Q in 𝓝 P,
    ∀s,obey Q s → s∈Icc (-M) M ∧ ∀x∈Ioo 0 t,0<testR Q e x s:=by
  obtain ⟨M,hm,hh⟩:=estimate h
  have hr:∀ᶠ u:ℝ×Base×ℝ in 𝓝 (0,P,0),∀s∈Icc (-M) M,obey u.2.1 s → 0<testR u.2.1 u.1 u.2.2 s:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    by_cases hx:obey P x
    · have hc:Continuous (fun z:(ℝ×Base×ℝ)×ℝ=>testR z.1.2.1 z.1.1 z.1.2.2 z.2):=by
        have hj:Continuous (fun z:(ℝ×Base×ℝ)×ℝ=>speed z.1.2.1 z.1.2.2 z.2):=by
          simp [speed,hom,Base.W,SecWeak.S,Base.a,Base.b,Base.h,Base.d];constructor <;> fun_prop
        exact hj.snd.neg.sub ((continuous_snd.add continuous_fst.fst).mul hj.fst)
      filter_upwards [(hc.tendsto ((0,P,0),x)).eventually (eventually_gt_nhds (good h hx))] with z hz _;exact hz
    have hc:IsClosed {z:(ℝ×Base×ℝ)×ℝ|obey z.1.2.1 z.2}:=by
      have:=cont_lo;have:=cont_hi
      exact (isClosed_le continuous_const ((cont_lo.comp continuous_fst.snd.fst).mul continuous_snd)).inter
        (isClosed_le continuous_const ((cont_hi.comp continuous_fst.snd.fst).mul continuous_snd))
    filter_upwards [hc.isOpen_compl.mem_nhds (show ((0,P,0),x)∉{z:(ℝ×Base×ℝ)×ℝ|obey z.1.2.1 z.2} from hx)] with z hz hv;exact (hz hv).elim
  obtain ⟨U,hU,V,hV,hW⟩:=mem_nhds_prod_iff.mp hr
  have hx:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  obtain ⟨e,he,hu⟩:=(hx.and ((show ∀ᶠ e in 𝓝 (0:ℝ),e∈U from hU).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  obtain ⟨Y,hY,Z,hZ,hV⟩:=mem_nhds_prod_iff.mp hV
  obtain ⟨a,b,⟨ha,hb⟩,hl⟩:=mem_nhds_iff_exists_Ioo_subset.mp hZ
  refine ⟨M,e,b,hm,he,hb,?_⟩
  filter_upwards [hh,hY] with Q hq hy s hs
  exact ⟨hq _ hs,fun x hx=>hW (a:=(e,Q,x)) ⟨hu,hV ⟨hy,hl ⟨ha.trans hx.1,hx.2⟩⟩⟩ s (hq _ hs) hs⟩
end Chambers.Skies.Median.Jet.Compact