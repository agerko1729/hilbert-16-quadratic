import SecRotor261

/-! The marked equilibrium is a focus exactly up to
the first node parameter. Exclusion at the node is
uniform in the coefficients. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Base
open Chambers.Affine Node Node.Elliptic Wheel
variable (P : Base) {s t : ℝ}

theorem topleft : 1-P.stop=P.stop*P.C := by
  have h : 0<1+P.C := by linarith only [P.positive]
  unfold stop
  field_simp;ring

theorem scale (ht : t<P.stop) : t*P.C<1-t := by
  have hu : 0<1+P.C := by linarith only [P.positive]
  linarith only [P.topleft,mul_lt_mul_of_pos_right ht hu]

theorem rotates (ht : t∈Ico 0 P.stop) : Rotor (P.F t) := by
  have h₁ : -P.C≤P.x/2 := by nlinarith only [P.positive,P.radius,sq_nonneg (P.u-1)]
  have h₂ := P.scale ht.2
  have hf : Focus (jac (P.F t) 0) := by
    rw [Focus,trace_jac,determinant_jac,←sub_pos,P.test]
    have h₃ := mul_nonneg ht.1 P.positive
    nlinarith only [h₂,h₃]
  have hv : 0<(jac (P.F t) 0).1.2 := by
    rw [F,jac_left]
    simp [B,W,SecWeak.S,act,jac,compose]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ ht.1]
  exact ⟨by rw [F,SaddleForm.vel_left,W,(SecWeak.origin ..).1,act_zero],
    fun _ hp => pos_of_mul_pos_right (hf.sign hp) hv.le⟩

theorem contW : Continuous W := by
  unfold W
  apply SecWeak.continuousS
  · unfold a SecWeak.A x u r v;fun_prop
  · unfold v;fun_prop
  · unfold h SecWeak.H x u r;fun_prop
  unfold d x r;fun_prop

theorem contF : Continuous (fun z : Base × ℝ => z.1.F z.2) :=
  SaddleForm.left_cont (contW.comp continuous_fst) (by unfold B x u;fun_prop)

theorem contStop : Continuous stop := by
  have hc : Continuous C := by unfold C x u;fun_prop
  exact continuous_const.div (continuous_const.add hc) (fun P => by dsimp;linarith [P.positive])

def endTrace := P.a-P.u+(P.x/2+P.C)*P.d

theorem trace_stop : tr (P.F P.stop) (peg 1)=P.stop*P.endTrace := by
  rw [flow,topleft];unfold endTrace;ring

theorem stays (ht : t∈Ico 0 P.stop) (hd : 0<P.d) (he : 0≤P.endTrace) :
    0<tr (P.F t) (peg 1) := by
  rw [flow]
  unfold endTrace at he
  linarith only [mul_nonneg ht.1 he,mul_lt_mul_of_pos_right (P.scale ht.2) hd]

variable {P}
namespace Valid
variable (w : P.Valid)
include w

def path : Route where
  F := P.F
  top := P.stop
  cont := SaddleForm.left_cont continuous_const (by unfold B;fun_prop)
  sole := fun t _ => w.sole t
  saddle := fun t _ => P.saddle t
  rotor := fun _ ht => P.rotates ⟨ht.1.le,ht.2⟩
  trace := fun t ht => (P.mark t).symm ▸ mul_pos ht.1 (by linarith only [w.pos])
  good := fun t _ => (w.infinity t).1
  lead := fun t _ => w.leading t
  one := fun t _ => (w.infinity t).2
  turn := fun _ _ _ _ h => w.rising h

theorem nodal : Nonfocal (P.F P.stop) := by
  intro p hp
  by_cases hn : p=0
  · subst p
    have h := P.test P.stop
    rw [P.topleft,sub_self,mul_zero] at h
    linarith only [h]
  linarith only [(w.sole _).2.2 _ hp hn,sq_nonneg (tr (P.F P.stop) p)]

theorem bounded (ht : t∈closure w.path.seen) : t<P.stop := by
  have hu : w.path.seen⊆Iic P.stop := by
    rintro _ ⟨x,K,h⟩;exact h.ht.2.le
  apply (show t≤P.stop from closure_minimal hu isClosed_Iic ht).lt_of_ne
  intro he
  rw [he] at ht
  have h := w.nodal.near (w.infinity _).1 (w.sole _).simple
  obtain ⟨u,⟨x,K,k⟩,hh⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
    ((w.path.cont.tendsto P.stop).eventually h)).exists
  obtain ⟨z,T,hz,_⟩ := k.lift
  exact hh.2.2.1 _ _ hz

theorem starts (hf : P.first<0) : w.path.seen.Nonempty := by
  rw [←P.value] at hf
  obtain ⟨R,_,hR⟩ := Hopf.cubic w.weak.sole.1 w.weak.trace w.weak.sole.2.1 hf.ne
  have hc : Tendsto (fun t => (P.F t,(0:Plane))) (𝓝[>] (0:ℝ)) (𝓝 (P.W,0)) := by
    rw [←P.begin]
    exact ((w.path.cont.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈w.path.interval := Ioo_mem_nhdsGT P.length
  obtain ⟨t,ht,h⟩ := (hs.and (hc.eventually (hR 1 one_pos))).exists
  obtain ⟨G,hG,_⟩ := (h (w.sole _).1).2 (mul_neg_of_pos_of_neg (w.path.trace _ ht) hf)
  obtain ⟨x,hx⟩ := w.path.crossing ht hG.1.1.1
  exact ⟨t,x,G,hx⟩

theorem case_one (hf : P.first<0) (hd : 0<P.d) (he : 0≤P.endTrace) : w.path.Works :=
  Route.sufficient (w.starts hf) fun _ h hp =>
    ⟨w.bounded h,P.stays ⟨hp.le,w.bounded h⟩ hd he⟩

end Valid

abbrev Live := {P : Base // P.Valid}

theorem varies : Route.Varies (fun P : Live => P.2.path) := by
  intro Q t ht
  have h : ∀ᶠ P : Live in 𝓝 Q,t<P.1.stop :=
    (contStop.comp continuous_subtype_val).continuousAt.eventually_const_lt ht.2
  exact ⟨h.mono fun _ hy => ⟨ht.1,hy⟩,(contF.comp (show Continuous (fun P : Live => (P.1,t)) by fun_prop)).continuousAt⟩

end Chambers.SecPair.Base
