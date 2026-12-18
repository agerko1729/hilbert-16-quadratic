import DuplexWork261
import DuplexAxial261

/-! The strict projective monotonicity test for the entire
regular simultaneous Hopf locus. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dual
open FourCycles (wedge)
variable {a b c : ℝ}

theorem level_eq (u : Space) (h : W a u≠0) :
    1+a*(proj a u).1=u.2/W a u := by
  unfold proj
  field_simp
  unfold W;ring

theorem extended_excludes (ha : 1<a) (h : b*(a-2*c)<0) (hc : c< -a)
    (hi : ¬badInfinity (F a b c)) (hs : SimpleZeros (F a b c)) :
    ¬circuit (F a b c) := by
  intro he
  obtain ⟨N⟩ := network_of_circuit he
  obtain ⟨p,hp,hy⟩ := axis_pivot ha h (by linarith only [hc,ha]) hi hs N
  let C := cert ha h
  have side (u : Space) (hu : u∈N.support) : 0<W a (p,1)*W a u := by
    have hv := C.uncut_side hp.uncut hu
    change 0<Dulac.cut (slope a) (p,1)*Dulac.cut (slope a) u at hv
    rwa [cut_eq,cut_eq] at hv
  obtain ⟨q,hq⟩ := N.inhabit
  have h₀ := left_ne_zero_of_mul (side _ (N.knot_mem hq)).ne'
  have hn (u : Space) (hu : u∈N.support) := right_ne_zero_of_mul (side _ hu).ne'
  let m := proj a (p,1)
  have hm : 1+a*m.1=1/W a (p,1) := level_eq _ h₀
  let w : Weight := ⟨a,b,c,m.1,ha,h,hc,hm.symm ▸ one_div_ne_zero h₀⟩
  have center : (w.m,0)=proj a (p,1) := by simp [w,m,proj,hy]
  have height (u : Space) (hu : u∈N.support) :
      w.dist (proj a u).1=u.2*(W a (p,1)/W a u) := by
    change (1+a*(proj a u).1)/(1+a*m.1)=_
    rw [level_eq u (hn u hu),hm]
    field_simp
  have quotpos (u : Space) (hu : u∈N.support) : 0<W a (p,1)/W a u :=
    div_pos_iff.mpr (mul_pos_iff.mp (side u hu))
  let k := Network.sense (F a b c) p*W a (p,1)
  let V := fun s => k*w.value (proj a s)
  apply N.strict_no V
  · intro s hs
    have hne := hn _ (N.knot_mem hs)
    have hd : ContinuousAt (proj a) s := by
      have hw : Continuous (W a) := by unfold W;fun_prop
      unfold proj
      fun_prop
    exact continuousAt_const.mul (w.cont.continuousAt.comp hd)
  intro i j z e
  let R := fun t => proj a (z t)
  let r := fun t => Network.sense (F a b c) p * Sense.speed (F a b c) p (z t) / (W a (z t))^2
  let L := fun t => w.mass (R t).1
  have hu (t) := N.track_mem e t
  have ht (t) : 0≤(z t).2 := (N.disk_mem (hu t)).2
  have hr (t) : 0<r t := div_pos (hp.turning e t) (sq_pos_of_ne_zero (hn _ (hu t)))
  have hl (t) : 0<L t := by
    apply w.clear
    unfold R; rw [height _ (hu t)]
    exact mul_nonneg (ht t) (quotpos _ (hu t)).le
  have spatial (t) : 0<w.dist (R t).1 ∨ ∀ s,w.dist (R s).1=0 := by
    unfold R
    rcases N.height.dichotomy e with h'|h'
    · right
      intro s;rw [height _ (hu s),h' s,zero_mul]
    left
    rw [height _ (hu t)]
    exact mul_pos (lt_of_le_of_ne (ht t) (h' t).symm) (quotpos _ (hu t))
  have hd (t) : HasDerivAt (V ∘ z) (r t*L t*(R t).2^2) t := by
    have hf := push_rate e.orbit t (hn _ (hu t))
    have he : wedge (-W a (z t) • push a b c (R t)) (w.flow (R t))=0 := by
      simp [wedge,Weight.flow,w];ring
    apply ((w.work hf (spatial t) he).const_mul k).congr_deriv
    rw [center]
    have hw := wedge_rate hp.zero (z t) h₀ (hn _ (hu t))
    simp only [comp_apply,k,R,L,r]
    linear_combination (Network.sense (F a b c) p * w.mass (proj a (z t)).1*(proj a (z t)).2^2)*hw
  refine C.strict_on e.orbit (fun t => (hd t).differentiableAt) (fun t => ?_) (fun t h₁ => ?_)
  · rw [(hd t).deriv];exact mul_nonneg (mul_pos (hr t) (hl t)).le (sq_nonneg _)
  rw [(hd t).deriv]
  exact mul_pos (mul_pos (hr t) (hl t)) (sq_pos_of_ne_zero (div_ne_zero h₁ (hn _ (hu t))))

theorem dual_any (ha : 1<a) (h : b*(a-2*c)<0)
    (hi : ¬badInfinity (F a b c)) (hs : SimpleZeros (F a b c)) : Hopf.Dual (F a b c) 0 second := by
  apply clean ha h hi hs
  rcases lt_or_ge c (-a) with hc|hc
  · exact extended_excludes ha h hc hi hs
  apply (cert ha h).no_circuit hi hs (separates ha h)
  exact .inr ((le_div_iff₀ (zero_lt_one.trans ha)).mpr (by linarith only [hc]))

end Chambers.Dual
