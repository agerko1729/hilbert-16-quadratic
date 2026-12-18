import SctCutNear261

/-! Transport to the clean matched locus in the
    nonnegative-bend case at simultaneous collision. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
open Sct (Base)
open Chambers.Sct.Cut
variable {m : Motion} {s : ℝ} {f : Coeff}

def tilt (m : Motion) (s : ℝ) := m.H (-s)/(2*m.A (-s))

theorem Collision.angle (h : m.Collision s) :
    0<m.tilt s ∧ m.B (-s)=m.A (-s)*(m.tilt s)^2 ∧ m.H (-s)=2*m.A (-s)*(m.tilt s) := by
  have ha := zero_lt_one.trans h.high
  have hd : 0<m.H (-s) := by
    unfold H;exact sub_pos.mpr ((mul_neg_of_neg_of_pos h.other (pow_pos h.slope 2)).trans_le h.trace)
  have he : m.H (-s)=2*m.A (-s)*(m.tilt s) := (mul_div_cancel₀ _ (mul_pos two_pos ha).ne').symm
  refine ⟨div_pos hd (mul_pos two_pos ha),?_,he⟩
  have hg:=h.zero;unfold margin at hg
  rw [he] at hg
  apply mul_left_cancel₀ ha.ne'
  linear_combination hg/4

theorem Collision.wall (h : m.Collision s) {t : ℝ} (ht : t∈Icc 0 s) : Sct.Cut.Wall (m.edge t) := by
  rcases ht.2.lt_or_eq with e|rfl
  · have he:=h.hits.2 _ ⟨ht.1,e⟩
    exact ⟨he.1.1,by change m.H (-t)^2≤4*m.A (-t)*m.B (-t);simpa using he.1.2.le,
      (m.edge_wall t).1,he.2.2.1⟩
  have he:=h.zero
  unfold margin at he
  exact ⟨zero_lt_one.trans h.high,(sub_eq_zero.mp he).symm.le,(m.edge_wall _).1,h.slope⟩

theorem Collision.junction (h : m.Collision s) (hr : ∀ᶠ T in 𝓝 (m.edge s), ready T)
    (hf : ∀ t∈Ico 0 s,(m.edge t).Raised f) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), (cutLift (nudge (m.edge s) k k)).Chosen f := by
  have hc : Continuous (fun z : ℝ×Plane=>nudge (m.edge z.1) z.2.1 z.2.2) :=
    cont_nudge.comp ((m.cEdge.comp continuous_fst).prodMk continuous_snd)
  have hv : ∀ᶠ z : ℝ×Plane in 𝓝 (s,(0,0)), ready (nudge (m.edge z.1) z.2.1 z.2.2) := by
    apply (hc.tendsto _).eventually
    simpa only [nudge_zero] using hr
  obtain ⟨δ,hd,hv⟩ := Metric.eventually_nhds_iff.mp hv
  obtain ⟨u,hu,he⟩ := exists_between (max_lt h.hits.1 (sub_lt_self s hd))
  have h₀ : u∈Ico 0 s := ⟨(le_max_left ..).trans hu.le,he⟩
  have hr {x y z : ℝ} (hx : x∈Icc u s) (hy : y∈Ico 0 δ) (hz : z∈Ico 0 δ) :
      ready (nudge (m.edge x) y z) := by
    apply hv (y:=(x,y,z))
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
      abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonneg hy.1,abs_of_nonneg hz.1]
    exact max_lt (by linarith only [hx.1,hu,le_max_right 0 (s-δ)]) (max_lt hy.2 hz.2)
  let P:=m.edge u
  have hu : Tendsto (fun t=>P.d+t) (𝓝[>] (0:ℝ)) (𝓝[>] P.d) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hi : Continuous (fun t=>P.d+t) := by fun_prop
      simpa using (hi.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    exact (eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).mono fun t ht=>lt_add_of_pos_right P.d ht
  filter_upwards [hu.eventually (hf _ h₀),show ∀ᶠ k in 𝓝[>] (0:ℝ), k∈Ioo 0 δ from Ioo_mem_nhdsGT hd] with k hq hk
  have hstart : (cutLift (nudge P 0 k)).Chosen f := by
    unfold nudge;rw [sub_zero];exact hq.2
  have hp : P.h^2<4*P.a*P.b := by
    change m.H (-u)^2<4*m.A (-u)*m.B (-u)
    simpa using (h.hits.2 _ h₀).1.2
  have hz : k∈Ico 0 δ := ⟨hk.1.le,hk.2⟩
  have hpre : (cutLift (nudge P k k)).Chosen f := by
    have hi : Continuous (fun x=>nudge P x k) := by unfold nudge;fun_prop
    refine Sct.Cut.along (L:=fun x=>nudge P x k) isPreconnected_Icc hi.continuousOn ?_ (left_mem_Icc.mpr hk.1.le) (right_mem_Icc.mpr hk.1.le) hstart
    intro t ht
    exact ((h.wall ⟨h₀.1,he.le⟩).pass ht.1 hk.1 (fun _=>hp)
      (hr (left_mem_Icc.mpr he.le) ⟨ht.1,ht.2.trans_lt hk.2⟩ hz)).1
  have hi : Continuous (fun x=>nudge (m.edge x) k k) := cont_nudge.comp (m.cEdge.prodMk (continuous_const (y:=(k,k))))
  refine Sct.Cut.along (L:=fun x=>nudge (m.edge x) k k) isPreconnected_Icc hi.continuousOn ?_ (left_mem_Icc.mpr he.le) (right_mem_Icc.mpr he.le) hpre
  intro t ht
  exact ((h.wall ⟨h₀.1.trans ht.1,ht.2⟩).pass hk.1.le hk.1 (fun e=>(hk.1.ne' e).elim) (hr ht hz hz)).1

theorem Collision.large (h : m.Collision s) (ha : 1≤m.B (-s)-m.D (-s)*m.tilt s)
    (hf : ∀ t∈Ico 0 s,(m.edge t).Raised f) : Base.negativeAccess f := by
  have hL : Large (m.edge s) (m.tilt s) :=
    ⟨zero_lt_one.trans h.high,h.angle.2.1,h.angle.2.2,h.trace,h.angle.1,ha⟩
  obtain ⟨k,hh,hk⟩ := ((hL.cool (f:=f) (m.edge_wall s).1 (m.edge_wall s).2 h.slope).and
    (h.junction hL.near hf)).exists
  exact hh hk
end Chambers.SecWeak.Contact.Motion

namespace Chambers.Sct.Base
open SecWeak.Contact (Motion)
variable {f : Coeff}

def smallBend (f : Coeff) := ∃ m : Motion,∃ s,m.Collision s ∧
    m.B (-s)-m.D (-s)*m.tilt s<1 ∧ ∀ t∈Ico 0 s,(m.edge t).Raised f

theorem frontHigh.final_case (hf : frontHigh f) : negativeAccess f ∨ smallBend f := by
  rcases hf.alternative with h|⟨m,s,h,hf⟩
  · exact .inl h
  rcases lt_or_ge (m.B (-s)-m.D (-s)*m.tilt s) 1 with he|he
  · exact .inr ⟨m,s,h,he,hf⟩
  exact .inl (h.large he hf)
end Chambers.Sct.Base
