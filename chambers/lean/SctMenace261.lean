import SctGlideEnd261

/-! Along a regular one-orbit shear, a saddle
    circuit is impossible even at zero trace.
    At a simple weak attractor any exterior
    guard would contradict the detuned count. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Menace
open Wheel Chambers.Affine
open Node.Elliptic (Sole Trap Related)
variable {f g k : Coeff} {P : Base} {K : Set Plane} {t s : ℝ}
structure Stage (g : Coeff) : Prop where
  sole : Sole g
  rotor : Rotor g
  inf : ¬badInfinity g
  leading : leadingTag g=0
structure Start (g : Coeff) : Prop extends Stage g where
  trace : 0<tr g 0
  reg : g∈U
  one : (sizes g 0).2=1
theorem Start.trap (h : Start g) : Trap g :=
  Sct.trapped (regular_forced h.reg h.sole.1 (h.one.trans_ne one_ne_zero)) h.rotor h.sole.2.1
theorem Start.conflict (h : Start g) (ha : Advance g k) (hg : Guard k K)
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Inside (bias g (2*t)) K) : False := by
  have hl:=leading_of_good_infinity h.inf
  have he:=((noPair_near h.reg h.sole.1 h.one.le).and
    ((h.sole.near hl).and (good_infinity_persists h.inf)))
  have hv:=(bias_limit g 1).eventually he
  simp only [one_mul] at hv
  obtain ⟨t,ht,⟨hn,hs,hi⟩,H,hH,hR,p,hp,hp',hv⟩ := (eventually_mem_nhdsWithin.and (hv.and hh)).exists
  rw [bias_spin] at hv
  have ht' : 0<tr (bias g t) 0 := by rw [bias_tr];exact add_pos h.trace (mul_pos two_pos ht)
  have hb := (h.rotor.biased t).base
  have hc := (ha.conflict_tilt hg ht hH hR hp hp' hv h.rotor ht' (leading_of_good_infinity hi) (hs hb).simple (hs hb).2.1).self_of_nhds
  rw [tilt_base] at hc;exact hc (hn hb)

theorem Start.forward (h : Start g) (ha : Advance g k) (hk : Stage k) : ¬circuit k ∧ Trap k := by
  have hl := leading_of_good_infinity h.inf
  refine ⟨?_,h.trap.motion h.rotor hl h.sole.simple h.sole.2.1 h.trace.le hk.rotor ha⟩
  intro he
  obtain ⟨K,hK,hs⟩ := hk.sole.network hk.rotor hk.inf (by rw [hk.leading];norm_num) he
  apply h.conflict ha hK
  filter_upwards [self_mem_nhdsWithin,(bias_limit g 2).eventually
    ((h.trap.birth h.rotor hl h.sole.simple h.sole.2.1).and (nearby hl h.sole.simple h.sole.2.1))]
    with t ht hh
  have hz := (h.rotor.biased (2*t)).base
  have ht' : 0<tr (bias g (2*t)) 0 := by rw [bias_tr];exact add_pos h.trace (mul_pos two_pos (mul_pos two_pos ht))
  obtain ⟨H,hH,hm⟩ := (hh.1 ⟨hz,ht'⟩).self_of_nhds hz
  exact inside hK hs ha h.rotor hh.2.2 hH hm

theorem stage (v : P.Loose) (hz : P.z<0) (ht : t∈Ico 0 (P.stop 0)) : Stage (P.F 0 t) := by
  have hv := v.op.valid (neg_pos.mpr hz)
  have hg := hv.shears (-t)
  have hc := hv.backFace (t:= -t) (by rw [Base.op_stop,abs_neg,abs_of_nonneg ht.1];exact ht.2)
  rw [P.op_shear] at hg
  have hs := sole_reverse (hv.sole (e:=0) le_rfl (-t))
  rw [P.op_shear,reverse_twice] at hs
  exact ⟨hs,P.backRotor ht,reverse_infty (fun e => hc.sector.infty.1 (hg.infinity e)),
    (Node.left_tag (P.norm le_rfl _) _).trans (v.gap.nodal _)⟩

theorem start (v : P.Loose) (hz : P.z<0) (ht : t∈Ioo 0 (P.stop 0))
    (hj : JoinedIn U f (P.F 0 t)) (ho : (field f).cycles.encard=1) : Start (P.F 0 t) := by
  have h:=stage v hz ⟨ht.1.le,ht.2⟩
  exact ⟨h,by rw [Base.mark];have:=ht.1;positivity,hj.target_mem,Node.Elliptic.one_at hj h.sole ho⟩

def point (f g k : Coeff) := Start g ∧ Advance g k ∧ JoinedIn U f g

theorem reach_of_frequent (hh : ∃ᶠ g in 𝓝 k,point f g k) (he : localClass k) : Related f k := by
  obtain ⟨a,ha⟩:=he.2
  obtain ⟨g,⟨h,_,hj⟩,ha'⟩:=(hh.and_eventually ha).exists
  exact ha.prepend (hj.trans (ha' ⟨h.sole.1,h.trace⟩ h.reg).symm)

theorem absence (v : P.Loose) (hh : ∃ᶠ g in 𝓝 P.W,point f g P.W)
    (hp : P.first<0) : Hopf.Clean P.W 0:=by
  apply v.clean
  intro K hK
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)
  have ha := P.value.trans_lt hp
  obtain ⟨_,_,hb⟩ := Hopf.cubic v.sole.1 (SecWeak.origin ..).2.1 v.sole.2.1 ha.ne
  have hc : Continuous (fun g : Coeff=>(g,(0:Plane))) := by fun_prop
  obtain ⟨g,⟨hg,hA,_⟩,hd⟩ := (hh.and_eventually (eventually_eventually_nhds.mpr
    ((hc.tendsto P.W).eventually (hb ε hε)))).exists
  apply hg.conflict hA hK
  have hl:=leading_of_good_infinity hg.inf
  filter_upwards [self_mem_nhdsWithin,(bias_limit g 2).eventually
    (hd.and (hg.sole.near hl))] with t ht hh
  have hr:=hg.rotor.biased (2*t)
  have ht' : 0<tr (bias g (2*t)) 0:=by rw [bias_tr];exact add_pos hg.trace (mul_pos two_pos (mul_pos two_pos ht))
  obtain ⟨H,hH,hsub,_⟩:=(hh.1 hr.base).2 (mul_neg_of_pos_of_neg ht' ha)
  have hb := periodic_guard hr (hh.2 hr.base).2.1 hH.1.1.1 hH.1.2.2
  have hu := RegularRim.of_orbit hH.1.1.1
  obtain ⟨r,_,hq⟩ := hb.point (show ((1,0):Plane)≠0 by simp)
  exact ⟨_,hb,hu,_,hq.1,he (hsub hq.1),(hb.moving hq).resolve_right (hu _ hq)⟩
end Chambers.Sct.Menace
