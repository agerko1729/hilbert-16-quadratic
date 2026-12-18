import SctMatched261

/-! Both signs of the middle direction, including the
    zero-slope line. A clean weak attractor remains clean
    under a decrease of saddle trace with fixed gap. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Wheel Chambers.Affine
open Node.Elliptic (Sole)
variable (P : Base)
def op : Base := (((P.a,P.b),(-P.h,-P.d)),-P.z)
theorem op_eq : P.op.W=reverse P.W := by
  ext i;fin_cases i <;> simp [W,SecWeak.S,reverse,reflect,op,a,b,d,h] <;> ring
theorem op_op : P.op.op=P := by simp [op,a,b,h,d,z]
theorem op_w : P.op.w=P.w := by unfold w op b d z;ring
theorem op_k : P.op.k=P.k := by unfold k op a d z;ring
theorem op_first : P.op.first= -P.first := by unfold first SecWeak.ell op a b h d;ring

structure Loose : Prop where
  gap : SecWeak.Gap P.a P.b (-P.h)
  zero : P.cubic P.z=0
  middle : P.w<P.k
def Calm := P.Loose ∧ Hopf.Clean P.W 0 ∧ P.first<0

variable {P} {Q : Base} {f : Coeff}

theorem Valid.loose (h : P.Valid) : P.Loose := ⟨h.gap,h.zero,h.middle⟩
theorem Pure.calm (h : P.Pure) : P.Calm := ⟨h.1.loose,h.2⟩
theorem Loose.valid (h : P.Loose) (hz : 0<P.z) : P.Valid := ⟨h.gap,h.zero,h.middle,hz⟩
theorem Loose.op (h : P.Loose) : P.op.Loose := by
  refine ⟨⟨h.gap.1,?_⟩,?_,by rw [P.op_w,P.op_k];exact h.middle⟩
  · change (-(-P.h))^2<4*P.a*P.b;simpa using h.gap.2
  have he:=h.zero
  unfold cubic at he
  change (-P.z)^3-(-P.d)*(-P.z)^2+(1+P.b-P.a)*(-P.z)+(-P.h-(-P.d))=0
  linear_combination -he

theorem Loose.disc (h : P.Loose) : 0<delta P.W := by
  have he:=h.zero
  unfold cubic at he
  have hv : P.h=P.d-(P.z^3-P.d*P.z^2+(1+P.b-P.a)*P.z) := by linarith only [he]
  have ht : delta P.W=(P.k-P.w)^2*(4*(P.k-P.w)+(3*P.z-P.d)^2) := by
    simp [delta,Binary.delta,W,SecWeak.S,k,w,hv];ring
  rw [ht];have :=sub_pos.mpr h.middle;positivity

theorem Loose.inf (h : P.Loose) : ¬badInfinity P.W := infinity_regular (h.gap.leading _) h.disc.ne'
theorem Loose.sole (h : P.Loose) : Sole P.W := h.gap.sole _
theorem Loose.clean (h : P.Loose) (he : ∀ K, ¬Guard P.W K) : Hopf.Clean P.W 0 := by
  have hr : Rotor P.W := SecWeak.rotor ..
  refine ⟨h.sole.1,h.sole.2.1,(SecWeak.origin ..).2.1,h.sole.simple,h.inf,?_,?_,?_⟩
  · intro hc
    obtain ⟨K,hK,_⟩ := h.sole.network hr h.inf (by rw [W,h.gap.nodal];norm_num) hc
    exact he K hK
  · intro z T hz
    have hG := hz.projects
    exact he _ (periodic_guard hr h.sole.2.1 hG (h.sole.surrounds _ hG))
  intro q hq hd _
  by_contra hn;exact (h.sole.2.2 q hq hn).not_gt hd

theorem Calm.available (v : P.Calm) : Hopf.available P.W :=
  Node.Elliptic.clean_available v.2.1 (P.value.trans_lt v.2.2)

theorem Loose.clean_of_advance (hg : P.Loose) (h : Advance f P.W)
    (hf : Hopf.Clean f 0) (ha : Hopf.first f 0<0) (hr : Rotor f) : Hopf.Clean P.W 0 := by
  apply hg.clean
  intro K hK
  have hl := nearby (leading_of_good_infinity hf.infinite) hf.simple hf.positive
  have he := hf.near (Hopf.cubic hf.zero hf.trace hf.positive ha.ne)
  have hm : ∀ᶠ d in 𝓝[>] (0:ℝ), noPair (bias f d) := by
    have ht := ((bias_limit f 1).prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))).eventually he
    simp only [one_mul] at ht
    filter_upwards [ht,self_mem_nhdsWithin] with d hh hd
    have hs : 0<tr (bias f d) 0 := by rw [bias_tr,hf.trace,zero_add];exact mul_pos (by norm_num) hd
    obtain ⟨hu,hv⟩ := (hh (hr.biased d).base).2 (mul_neg_of_pos_of_neg hs ha)
    exact (noPair_near hu (hr.biased d).base (le_of_eq (congrArg Prod.snd hv))).self_of_nhds (hr.biased d).base
  have hv := weak_birth hf.zero hf.trace hf.positive (t:=2) (by linarith only [ha])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)
  obtain ⟨d,hd,hn,⟨hs,he⟩,⟨_,he'⟩,G,hG,hsub⟩ :=
    (eventually_mem_nhdsWithin.and (hm.and (((bias_limit f 1).eventually hl).and
      (((bias_limit f 2).eventually hl).and hv)))).exists
  rw [one_mul] at hs he
  exact h.two hK hd (periodic_guard (hr.biased _) he' hG.1.1.1 hG.1.2.2)
    (RegularRim.of_orbit hG.1.1.1) hsub hr (by rw [bias_tr,hf.trace,zero_add];exact mul_pos (by norm_num) hd) he hs hn


theorem Calm.down (v : P.Calm) (h : Q.Loose) (ha : Q.a=P.a) (hb : Q.b=P.b) (hh : Q.h=P.h)
    (hd : Q.d≤P.d) : Q.Calm := by
  have hw : Advance P.W Q.W := by
    rw [W,W,ha,hb,hh];exact v.1.gap.turn (neg_le_neg hd)
  refine ⟨h,h.clean_of_advance hw v.2.1 (P.value.trans_lt v.2.2) (SecWeak.rotor ..),?_⟩
  refine lt_of_le_of_lt ?_ v.2.2
  unfold first SecWeak.ell
  rw [ha,hb,hh]
  have hu : 0<P.a+3*P.b := by linarith only [v.1.gap.1,v.1.gap.bpos]
  linarith only [mul_le_mul_of_nonneg_left hd hu.le]

theorem Chosen.wall (hp : P.Chosen f) {S : Set Base} (hS : IsPreconnected S)
    (hs : ∀ r∈S,Calm r) (hu : P∈S) (hv : Q∈S) : Q.Chosen f := by
  apply Hopf.approaches.wall hp (hS.image _ contW.continuousOn) _ (mem_image_of_mem W hu) (mem_image_of_mem W hv)
  rintro _ ⟨r,hr,rfl⟩
  have h := hs _ hr
  exact ⟨h.2.1.zero,h.2.1.trace,h.available⟩

theorem Calm.lower_access (h : P.Calm) (hz : 0<P.z) (ht : P.tail 0) (hf : P.Chosen f) : negativeAccess f := by
  have v := h.1.valid hz
  rcases lt_or_ge P.d 0 with hd|hd
  · exact ⟨P,v,hd,hf⟩
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), P.tail t := P.cont_tail.mem_nhds ht
  obtain ⟨t,ht,hh⟩ := ((eventually_mem_nhdsWithin (s:=Iio 0)).and (hh.filter_mono nhdsWithin_le_nhds)).exists
  have he : t≤P.d := le_trans (show t<0 from ht).le hd
  have hv := mem_image_of_mem P.lower (right_mem_Icc.mpr he)
  rw [v.end_lower] at hv
  refine ⟨_,(hh.valid v he).1,ht,hf.wall (isPreconnected_Icc.image _ (hh.cont v)) ?_ hv
    (mem_image_of_mem _ (left_mem_Icc.mpr he))⟩
  rintro _ ⟨u,hu,rfl⟩
  exact h.down (hh.descend v hu).loose rfl rfl rfl hu.2

end Chambers.Sct.Base
