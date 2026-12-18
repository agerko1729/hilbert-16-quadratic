import SingleEqual261
import SingleAnchor261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {a : Pair}
def Reply (a : Pair) := JoinedIn Pair.mixed (a.ride 1 (-a.β)) stop ∨
  ∃w:Flank.Well,w.Prime ∧ w.link.Pure ∧ JoinedIn Pair.mixed (a.ride 1 (-a.β)) w.boat
theorem reduce (h : a.Pure) : Reply a := by
  obtain ⟨v,k,A,m,r,u,hv,hk,hq,he⟩ := pack h.1 h.2.2.1 ((a.angle_static _ 0).trans h.2.1) h.2.2.2.1
  change a=model v k A m r u at he
  rcases lt_or_ge (2*m*r) (A-1) with hm|hm
  swap
  · left
    have hh := h.inside
    rw [he,pin_pair] at hh ⊢
    exact boundary hq hv hk hm hh
  obtain ⟨w,c,N,s,hc,hp,hg⟩ := Port.open_split hq.broad hv hk hm
  rw [←wall_eq,←he] at hc
  rcases lt_or_ge w.A 0 with ha|ha
  · left
    have hu := hq.equip hv hk hm hp hg ha
    have hd : (equip v k A m r u).data=a := (equip_eq hk.ne' (zero_lt_one.trans hq.width).ne').trans he.symm
    have hh := hu.reaches (hd.symm ▸ h)
    simpa only [Gear.face,hd] using hh
  have hi := hc.inlet h.1.good h.2.2.1 h.2.2.2.1
  have hj := hc.carry h.1.good h.inside
  rcases hi.lim ha with hs|⟨hs,ht,hr⟩
  · exact .inl (hj.trans (stream hs))
  rcases hr.eq_or_lt with hz|hz
  · exact .inl (hj.trans (hi.flat hz hs hj.target_mem))
  exact .inr ⟨w,⟨hi.toWide.base hs,hi.gap,ht.trans (neg_neg_of_pos hs),hz,hi.merit⟩,hc.pure h,hj⟩
theorem reaches {x : sourceFields 1 equalCounts} (hx : profile x=(1,2,1,1)) (hn : sizes x 0=(1,1)) :
    ∃a:Pair,∃e,JoinedIn U (reflect x) (a.form e) ∧
    (JoinedIn Pair.mixed (a.ride 1 e) stop ∨
      ∃w:Flank.Well,w.Prime ∧ w.link.Pure ∧ JoinedIn Pair.mixed (a.ride 1 e) w.boat) := by
  obtain ⟨a,e,h,hu,hj⟩ := simplex hx hn
  refine ⟨a,e,hu,?_⟩
  rcases reduce h with h|⟨w,hk,hl,hr⟩
  · exact .inl (hj.trans h)
  exact .inr ⟨w,hk,hl,hj.trans hr⟩
end Chambers.Twin.Branch.Mixed