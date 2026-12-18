import SctTail261
import SctAvoid261

/-! Lowering the saddle trace reaches a strict weak attractor
    within the three-direction locus whenever an outer trap exists. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Node.Elliptic (Trap)
variable (P : Base)

def score (t : ℝ) := SecWeak.ell P.a P.b P.h t
theorem cont_score : Continuous P.score := by unfold score SecWeak.ell;fun_prop
def tracePair (u : Plane) : Base := (P.slice u.1,u.2)
def board : Set Plane := (Icc 0 P.d ×ˢ Icc P.z (P.d^2+P.a)) ∩
  ({u | (P.tracePair u).cubic u.2=0} ∩ {u | 2*(P.tracePair u).w≤(P.tracePair u).k} ∩ {u | 0≤P.score u.1})

theorem compact_board : IsCompact P.board := by
  have hc : Continuous (fun u : Plane => (P.tracePair u).cubic u.2) := by
    unfold cubic d a b h tracePair slice;fun_prop
  have hw : Continuous (fun u : Plane => 2*(P.tracePair u).w) := by unfold w z d b tracePair slice;fun_prop
  have hk : Continuous (fun u : Plane => (P.tracePair u).k) := by unfold k z d a tracePair slice;fun_prop
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (((isClosed_eq hc continuous_const).inter
    (isClosed_le hw hk)).inter (isClosed_le continuous_const (P.cont_score.comp continuous_fst)))

variable {P} {u : Plane} {c : ℝ}

theorem Valid.steady (v : P.Valid) (hu : u∈P.board) : (P.tracePair u).Valid := by
  let Q := P.tracePair u
  have hg : SecWeak.Gap Q.a Q.b (-Q.h) := v.gap
  have hh : Q.cubic Q.z=0 := hu.2.1.1
  have he : SecWeak.D Q.a Q.b (-Q.h) (Q.z,1)=(1+Q.z^2)*Q.w := by
    unfold cubic at hh
    unfold SecWeak.D w
    linear_combination -Q.z*hh
  have hv := hg.pos (p:=(Q.z,1)) (by simp)
  have hw := pos_of_mul_pos_right (he ▸ hv) (by positivity)
  exact ⟨hg,hh,(show Q.w<2*Q.w by linarith only [hw]).trans_le hu.2.1.2,v.pos.trans_le hu.1.2.1⟩

theorem Valid.entry (v : P.Valid) (ht : Trap P.W) (hc : c∈Icc 0 P.d) (ha : P.tail c)
    (hs : 0<P.score c) : (c,(P.lower c).z)∈P.board := by
  obtain ⟨hv,hz⟩ := ha.valid v hc.2
  have hk := hv.max_width (v.propagate ht hc.2) hs
  have hd : (P.lower c).z≤c^2+P.a := hv.bound
  exact ⟨⟨hc,hz,hd.trans (by nlinarith only [hc.1,hc.2])⟩,⟨hv.zero,hk⟩,hs.le⟩

theorem Valid.cross (v : P.Valid) (hb : Trap P.W) (hd : 0<P.d) (hf : 0≤P.first) :
    ∃ c∈Ioc 0 P.d, P.tail c ∧ P.score c=0 := by
  rcases hf.eq_or_lt with he|hf
  · exact ⟨P.d,⟨hd,le_rfl⟩,v.tail,he.symm⟩
  have hh := v.entry hb ⟨hd.le,le_rfl⟩ v.tail hf
  obtain ⟨u,hu,hm⟩ := P.compact_board.exists_isMinOn ⟨_,hh⟩ continuous_fst.continuousOn
  have hv := v.steady hu
  have hd' : 0<u.1 := lt_of_not_ge fun h => (hv.negative h).not_ge hu.2.2
  obtain ⟨x,hx,hneg⟩ := hv.tail
  have ht : P.tail u.1 := ⟨x,hu.1.2.1.trans_lt hx,hneg⟩
  refine ⟨u.1,⟨hd',hu.1.1.2⟩,ht,le_antisymm ?_ hu.2.2⟩
  by_contra! hn
  have hT : ∀ᶠ t in 𝓝 u.1, P.tail t := P.cont_tail.mem_nhds ht
  obtain ⟨t,ht₁,hT,hs⟩ := ((show ∀ᶠ t in 𝓝[<] u.1, t∈Ioo 0 u.1 from Ioo_mem_nhdsLT hd').and
    ((hT.and (P.cont_score.continuousAt.eventually_const_lt hn)).filter_mono nhdsWithin_le_nhds)).exists
  exact ht₁.2.not_ge (hm (v.entry hb ⟨ht₁.1.le,ht₁.2.le.trans hu.1.1.2⟩ hT hs))

theorem Valid.recede (v : P.Valid) (hb : Trap P.W) (hd : 0<P.d) :
    ∃ c∈Ioc 0 P.d, P.tail c ∧ P.score c<0 := by
  rcases lt_or_ge P.first 0 with he|hf
  · exact ⟨P.d,⟨hd,le_rfl⟩,v.tail,he⟩
  obtain ⟨c,hc,ht,hh⟩ := v.cross hb hd hf
  have hT : ∀ᶠ t in 𝓝 c, P.tail t := P.cont_tail.mem_nhds ht
  obtain ⟨t,ht,hT⟩ := ((show ∀ᶠ t in 𝓝[<] c, t∈Ioo 0 c from Ioo_mem_nhdsLT hc.1).and
    (hT.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,⟨ht.1,ht.2.le.trans hc.2⟩,hT,?_⟩
  unfold score SecWeak.ell at hh ⊢
  have hp : 0<P.a+3*P.b := by linarith only [v.gap.1,v.gap.bpos]
  linarith only [hh,mul_lt_mul_of_pos_left ht.2 hp]

theorem Valid.access (v : P.Valid) (hb : Trap P.W) (hd : 0<P.d)
    {f : Coeff} (hf : P.Carries f) : Base.access f := by
  obtain ⟨c,hc,ht,he⟩ := v.recede hb hd
  have hs : ∀ Q∈P.lower '' (Icc c P.d), Q.Supported := by
    rintro _ ⟨s,h,rfl⟩
    exact (ht.descend v h).trapped (hc.1.le.trans h.1) (v.propagate hb h.2)
  have hpre := isPreconnected_Icc.image _ (ht.cont v)
  have h₁ := mem_image_of_mem P.lower (right_mem_Icc.mpr hc.2)
  have h₂ := mem_image_of_mem P.lower (left_mem_Icc.mpr hc.2)
  rw [v.end_lower] at h₁
  exact ⟨_,(ht.valid v hc.2).1,hc.1,he,hf.transfer hpre hs h₁ h₂⟩

end Chambers.Sct.Base
