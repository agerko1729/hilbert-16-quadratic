import SingleWheel261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {v k A m r u : ℝ} {w : Flank.Well}
def equip (v k A m r u : ℝ) : Gear := ⟨v,k^2,k^2*A,k*m,k*r,k^2*u⟩
theorem equip_eq (hk : k≠0) (ha : A≠0) : (equip v k A m r u).data=model v k A m r u := by
  unfold equip Gear.data Gear.d model P;dsimp;congr 1 <;>field_simp
theorem Sector.equip (h : Sector A m r u) (hv : 0<v) (hk : 0<k) (hm : 2*m*r<A-1)
    (hp : w.p=(u-A)/(A+r^2-2*m*r)) (hr : r*w.g<0) (hs : w.A<0) :
    (Mixed.equip v k A m r u).Live := by
  have hl : 0<A+r^2-2*m*r := by linarith only [hm,sq_nonneg r]
  have he : 0<r*(1-2*w.p) := by
    have he := mul_pos_of_neg_of_neg hr hs
    unfold Flank.Well.A at he
    rw [mul_mul_mul_comm,←pow_two] at he
    exact pos_of_mul_pos_left he (sq_nonneg _)
  have hh : 0<r*(A+r^2-2*m*r-2*(u-A)) := by
    have he' := mul_pos he hl
    have hd := (eq_div_iff hl.ne').mp hp
    rw [←hd];linarith only [he']
  have ht := sq_pos_of_pos hk
  refine ⟨hv,ht,lt_mul_of_one_lt_right ht h.width,mul_lt_mul_of_pos_left h.scale ht,?_,?_,?_,?_⟩
  · change (k*m)^2<k^2*u;rw [mul_pow];exact mul_lt_mul_of_pos_left h.roots ht
  · change 2*(k*m)+k*r<0;linarith only [mul_neg_of_pos_of_neg hk h.other]
  · dsimp [Mixed.equip];linarith only [mul_lt_mul_of_pos_left hm ht]
  dsimp [Gear.shade,Gear.gap,Mixed.equip];linarith only [mul_pos (mul_pos hk ht) hh]

theorem Port.Cabin.pure {a : Pair} {c : ℝ} {N : Matrix2} {p : Plane}
    (hc : Port.Cabin (a.form (-a.β)) w c N p) (hp : a.Pure) : w.link.Pure := by
  let b := w.link
  have hi := hc.inlet hp.1.good hp.2.2.1 hp.2.2.2.1
  have hr := hi.toWide.twin_rail hi.gap
  have hv := hc.frame.comp (hi.toWide.sec_pair hi.gap).inverse
  rw [←w.pin_link] at hv
  have hn : ¬circuit (b.form (-b.β)) := by
    intro he
    have he' := scale_circuit (inv_pos.mpr hc.pos) (hv.inverse.orbital.carry_circuit he)
    rw [inv_smul_smul₀ hc.pos.ne'] at he'
    exact hp.2.2.2.2.nocircuit he'
  have ha : (1:ℝ)^2=1 := by norm_num
  refine ⟨hr,hi.toWide.twin_one hi.gap,hi.opp,hi.toWide.focal.mpr hi.merit,b.root ha,b.regular_axis hr.good ha,
    by simp [Pair.rate],hr.simple _,(hr.inf _).1,hn,?_,?_⟩
  · intro z T hz
    have ho := (clockChange _ _ hc.pos.ne').symm.periodic (hv.conjugacy.symm.periodic hz.projects)
    obtain ⟨y,t,hy,_⟩ := Lift.of_periodic ho
    exact hp.2.2.2.2.no_orbit y t hy
  intro p hp hd he
  rcases hr.marks hp hd with h|h
  · exact h
  rw [h,Pair.rate] at he
  linarith only [he,hi.opp]
end Chambers.Twin.Branch.Mixed