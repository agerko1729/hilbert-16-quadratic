import LagoonStar261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
theorem more_right {v:ℝ→ℝ} {l:ℝ} (hv:HasDerivAt v l 0) (h:0<l):∀ᶠ t in 𝓝[>] (0:ℝ),v 0<v t:=by
  exact (less_right hv.neg (neg_neg_of_pos h)).mono fun _ hh=>neg_lt_neg_iff.mp hh
namespace Keel
variable {X:Keel} {b:Bool} {l:ℝ}
theorem Valid.meter (h:X.Valid b):0<Rich.R X.base (Rich.X X.base):=by
  let e:=(X.decode b).arm b
  have he:e.model=X.base:=h.base_eq
  have ht:0<e.d:=h.2.2.trans_eq (congrArg d h.back).symm
  have hp:0<e.P:=h.2.1.good.leading
  have hl:e.Live:=h.2.1.live
  let j:=Rich.X e.model
  have hk:e.d*j=e.κ:=Rich.X_eq e.model ht.ne'
  have hn:j≠e.α:=by
    intro hh
    rw [hh,e.key] at hk
    exact mul_ne_zero hp.ne' hl.idx_ne (by linarith only [hk])
  have hv:=hl.pass hp.ne' (h.2.1.strong h.sail.knot)
  have hh:=hv.2 (j,1) (by simpa [Hold.axis] using sub_ne_zero.mpr hn.symm)
  rw [←he]
  change 0<e.A*j^2+ -(e.C+e.d)*j*1+e.B*1^2+(e.d*j-e.κ*1)*_ at hh
  rw [hk] at hh
  change 0<e.A*j^2-(e.C+e.d)*j+e.B
  linarith only [hh]
def steer (X:Keel) (l:ℝ):=Hold.aim X.base l
def amount (X:Keel) (l:ℝ):=Hold.strength X.base l
def margin (X:Keel) (l x:ℝ):=X.der x-(3*x-X.d)*(x-l)
theorem Valid.strength (h:X.Valid b) (hn:Rich.X X.base≠l):0<X.amount l:=
  div_pos h.meter (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
theorem Valid.steer (h:X.Valid b) (hn:Rich.X X.base≠l) (hd:X.der X.z≠0):X.Pilot (X.rudder (X.steer l)):=by
  have hp:=h.strength hn
  refine ⟨X.steer l,l,?_,X.tilt _ hd⟩
  have he:=Hold.square X.base l h.2.2.ne' hn
  unfold Keel.steer
  exact ⟨fun p=>by rw [he];exact mul_nonneg hp.le (sq_nonneg _),fun p hu=>by rw [he];exact mul_pos hp (sq_pos_of_ne_zero hu)⟩
theorem Valid.measure (h:X.Valid b) (hn:Rich.X X.base≠l) (hd:X.der x≠0) (hc:X.base.cubic x=0):
    X.der x*X.dp (X.steer l) x=2*X.amount l*(x-l)*X.margin l x:=by
  let u:=X.steer l
  obtain ⟨ha,hb,he⟩:=Hold.laws X.base l h.2.2.ne' hn
  rw [X.index] at hb he
  change X.A+X.d*u.1=X.amount l at ha
  change -(X.d+X.C)+X.d*u.2-X.κ*u.1= -2*l*X.amount l at hb
  change X.B-X.κ*u.2=l^2*X.amount l at he
  have hf:X.force u x=X.amount l*(x-l)^2:=by
    unfold force rayD;linear_combination x^2*ha+x*hb+he
  have hv:X.fdot u x=2*X.amount l*(x-l):=by
    unfold fdot rayD;linear_combination 2*x*ha+hb
  rw [X.main _ hd hc,hv,hf];unfold margin;ring
theorem North.index_val (h:X.North):X.cost X.z= -X.Q/(1+2*X.Q):=by
  have hp:=h.q.1
  rw [cost,h.sound.radial,h.sound.ray];field_simp [h.hL.ne']
theorem North.compass (h:X.North) (u:Plane) (hz:0<X.dp u X.z) (hv:0<X.cost X.γ*X.dp u X.γ):
    ∀ᶠ t in 𝓝[>] (0:ℝ),(X.row u t).North → (X.row u t).Q<X.Q ∧ X.credit<(X.row u t).credit:=by
  have hj:HasDerivAt (fun t=>(X.row u t).z) (X.vdot u ((X.row u 0).z)) 0:=by
    rw [row₀];exact (X.dr u).snd.fst
  have ha:=X.dcost u hj (by rw [row₀];exact h.gray.ne')
  have hb:=(X.dcost u (h.dγ u) (by rw [row₀];exact h.ray.ne')).fun_pow 2
  simp only [row₀,Nat.cast_ofNat,Nat.reduceSub,pow_one] at ha hb
  have hk:=more_right ha (div_pos hz (sq_pos_of_pos h.gray))
  have he:=more_right hb (by rw [←mul_div_assoc,mul_assoc];exact div_pos (mul_pos two_pos hv) (sq_pos_of_pos h.ray))
  filter_upwards [hk,he] with t hk he ht
  simp only [row₀] at hk he
  rw [h.index_val,ht.index_val] at hk
  have hp:=h.q.1
  have hq:=ht.q.1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  exact ⟨by linarith only [hk],he⟩
theorem Valid.star (h:X.Valid true):∃u:Plane,X.Pilot (X.rudder u) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ),(X.row u t).North → (X.row u t).Q<X.Q ∧ X.credit<(X.row u t).credit:=by
  have hv:=h.north
  have hx:Rich.X X.base<0:=by rw [Rich.X,X.index];exact div_neg_of_neg_of_pos hv.hk h.2.2
  have hg:0<X.margin X.γ X.γ:=by simpa [margin] using hv.dg
  have hz:X.margin X.γ X.z<0:=by
    rw [margin,X.middle hv.disc.le,←X.total]
    linarith only [sq_pos_of_neg (sub_neg.mpr (hv.hz.trans hv.far))]
  have hc (z:ℝ):Continuous (fun l=>X.margin l z):=by unfold margin;fun_prop
  have hn:X.cost X.γ≠0:=by intro hh;have hu:=h.credit;simp [Keel.credit,hh] at hu
  have he:∃ᶠ l in 𝓝 X.γ,0<X.cost X.γ*(X.γ-l):=by
    rcases lt_or_gt_of_ne hn with hh|hh
    · exact (show ∀ᶠ l in 𝓝[>] X.γ,0<X.cost X.γ*(X.γ-l) from eventually_mem_nhdsWithin.mono
        (fun _ hl=>mul_pos_of_neg_of_neg hh (sub_neg.mpr hl))).frequently.filter_mono nhdsWithin_le_nhds
    exact (show ∀ᶠ l in 𝓝[<] X.γ,0<X.cost X.γ*(X.γ-l) from eventually_mem_nhdsWithin.mono
        (fun _ hl=>mul_pos hh (sub_pos.mpr hl))).frequently.filter_mono nhdsWithin_le_nhds
  obtain ⟨l,h₁,h₂,h₃,h₄⟩:=(he.and_eventually ((eventually_gt_nhds hv.far).and
    (((hc _).continuousAt.eventually_const_lt hg).and ((hc _).continuousAt.eventually_lt_const hz)))).exists
  have hj:Rich.X X.base≠l:=(hx.trans h₂).ne
  have hb:=h.strength hj
  refine ⟨X.steer l,h.steer hj hv.dz.ne',hv.compass _ ?_ ?_⟩
  · apply pos_of_mul_pos_right _ hv.dz.le
    rw [h.measure hj hv.dz.ne' X.root]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos two_pos hb) (sub_neg.mpr (hv.hz.trans h₂))) h₄
  apply pos_of_mul_pos_right _ hv.dg.le
  rw [mul_left_comm,h.measure hj hv.dg.ne' hv.gamma]
  linarith only [mul_pos (mul_pos hb h₁) h₃]
end Keel
end Lagoon
end Chambers.Sct.Inlet
