import FlankWell261
open Set
noncomputable section
namespace Chambers.Flank
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m n : Plane}
theorem unit_well (h : Tests.Split p m n) (hh : |p.g|=1) (ht : m.2=1) :
    ∃v:Well,v.Base ∧ v.raw p.B=p ∧ v.M=m ∧ v.N=n := by
  obtain ⟨w,hr,hA,hp,hm,hn⟩ := pack h hh ht
  have hq : w.q=p.q := congrArg Raw.q hp
  let v : Well := ⟨-p.q,w.X,w.B,w.Y,p.g⟩
  have hd : v.data=w := by
    unfold Well.data v
    simp only [neg_neg,←hq,←hA]
  have he := hq.symm ▸ h.q
  have ha := sub_neg.mp (neg_of_mul_pos_right hr.L he.le)
  have hb := sub_neg.mp (neg_of_mul_pos_right hr.R he.le)
  rw [hA] at ha
  refine ⟨v,⟨neg_pos.mpr h.q,hh,?_,ha,hr.B,hb⟩,?_,?_,?_⟩
  · change 0<(1-2*(-p.q))*p.g;linarith only [h.polar]
  · rw [Well.raw,hd];exact hp
  · rw [←v.cord.1,hd];exact hm
  rw [←v.cord.2.1,hd];exact hn

namespace Well
variable {v : Well} {t : ℝ}
structure Fork (v : Well) (t : ℝ) where
  l : ℝ
  n : ℝ
  lo : 1<l
  lt : l<n
  hi : n<v.a
  sum : v.T=v.A*(l+n)
  prod : t= -v.A*l*n

theorem fork (h : v.Base) (hj : (v.raw t).q≠ -1) (hs : Tests.Split (v.raw t) v.M v.N) :
    Nonempty (v.Fork t) := by
  obtain ⟨w,hp,hu⟩ := hs.roots
  obtain ⟨z,hz,hr,ht⟩ := hs.far hj w hu
  have hh : w.s<1 := by simpa [M,pole] using hp
  have ha := h.small hz ⟨hr,ht.trans (w.hrs.trans hh)⟩
  rw [ha] at ht
  change v.a⁻¹<w.r at ht
  have hy := w.hr.trans w.hrs
  have h₁ := w.sum
  have h₂ := w.prod
  change (v.raw t).d= -(v.raw t).B*(w.r+w.s) at h₁
  change (1+2*(v.raw t).q)*(v.raw t).g= -(v.raw t).B*w.r*w.s at h₂
  have hd : (v.raw t).d=v.T := by rw [v.terms h.unit]
  have hb : (v.raw t).B=t := by rw [v.terms h.unit]
  have hg : (1+2*(v.raw t).q)*(v.raw t).g=v.A := by rw [v.terms h.unit];unfold A;dsimp;ring
  rw [hd,hb] at h₁
  rw [hg,hb] at h₂
  have he := w.hr.ne'
  refine ⟨⟨w.s⁻¹,w.r⁻¹,(one_lt_inv₀ hy).mpr hh,(inv_lt_inv₀ hy w.hr).mpr w.hrs,
    (inv_lt_comm₀ w.hr (zero_lt_one.trans h.right)).mpr ht,?_,?_⟩⟩
  · rw [h₁,h₂];field_simp
  rw [h₂];field_simp

def Full (v : Well) (t : ℝ) := v.Base ∧ t^2<v.width ∧ Nonempty (v.Fork t) ∧ v.F t∈U ∧ sizes (v.F t) v.M=(2,2)
end Well

theorem display {k l : ℕ} {x : Row} (h : profile x=(1,2,k,l)) (hs : k+l=2) (hn : sizes x 0=(2,2)) :
    ∃ (v:Well) (t:ℝ),v.Full t ∧ JoinedIn U x.val (-v.F t) := by
  obtain ⟨p,m,n,hp,he,hr,hw,hj⟩ := enter h hs hn
  obtain ⟨q,r,s,hq,hl,ha,hb,hk,hz⟩ := hp.unit he hr hw
  obtain ⟨v,hv,he,hm,hn⟩ := unit_well hq ha hb
  let t := q.B
  change v.raw t=q at he
  have he' : v.F t=q.make := congrArg Raw.make he
  have hh := hq.gap
  rw [←he,v.terms hv.unit] at hh
  have ht : t^2<v.width := by unfold Well.width;dsimp only at hh;linarith only [hh]
  have hf := Well.fork hv (he.symm ▸ hl) (by rw [he,hm,hn];exact hq)
  refine ⟨v,t,⟨hv,ht,hf,he'.symm ▸ hk.target_mem,?_⟩,?_⟩
  · rw [hm,he'];exact hz
  rw [he']
  exact hj.trans (orient_joined (true,false) hk)
end Chambers.Flank