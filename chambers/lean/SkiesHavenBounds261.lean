import SkiesHavenEdge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Gust
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {d u t:ℝ} {f:Coeff}

open Wave.Tide (Extra)
theorem weak_need (h:w.Roots) (ht:Weak w) (hu:test w<0) (hg:¬Fence.Strict (field w.f) w.q):
    (lo w).δ<0 ∧ 0<(hi w).δ ∧ split w<w.C:=by
  have hyp (r:Mast w):0<(split w-w.C)*(r.σ*r.δ):=
    lt_of_not_ge (fun hd=>hg (Median.strict h r ht.le hd))
  have ha:=hyp (lo w)
  have hb:=hyp (hi w)
  rw [show (lo w).σ=1 from rfl,one_mul] at ha
  rw [show (hi w).σ= -1 from rfl,neg_one_mul] at hb
  have hd:=Mast.delta_diff w
  rcases mul_pos_iff.mp ha with he|he
  · have hr:=neg_pos.mp (pos_of_mul_pos_right hb he.1.le)
    exact (hu.not_gt (pos_of_mul_pos_right (hd ▸ sub_pos.mpr (hr.trans he.2)) (add_pos h.posA h.v).le)).elim
  exact ⟨he.2,neg_neg_iff_pos.mp (neg_of_mul_pos_right hb he.1.le),sub_neg.mp he.1⟩
theorem weak_bay (h:w.Roots) (ht:Weak w) (hu:test w<0) (hm:w.m<0)
    (hg:¬Fence.Strict (field w.f) w.q):Bay w:=by
  obtain ⟨_,hd,hs⟩:=weak_need h ht hu hg
  have hs:=seat_neg h ht.le hs.le
  obtain ⟨p,ho,hh⟩:=high h (weak_turn h ht) hd
  exact ⟨_,hh,ho,Haven.necessary (hh.small_direction ho hm) (hh.position ht).1
    (hh.back_pos ho hs) (hh.zero h.zn.2.1) hh.top (mt (hh.pull_expels ho) hg)⟩
theorem extra_bay (h:Extra w):Bay w:=by
  obtain ⟨h,ht,hu,he,hm,hv⟩:=h
  exact weak_bay h ht hu hm (not_strict h ht he hv)
theorem bound_pair (A:∀ w,Backing 2 1 w → Bay w → Basis 1 w.f)
    (B:∀ (w:Data) (f:Coeff),Extra w → Bay w → Holds (-1) w f → Basis (-1) f):Last.tally 2 3 1≤3:=by
  have h₁ (w:Data) (h:Backing 2 1 w):Basis 1 w.f:=(source_bay h).elim id (A w h)
  have h₂ (w:Data) (h:Backing 2 (-1) w):Basis (-1) w.f:=by
    rcases Wave.Tide.sink_ext h with he|⟨v,hv,he⟩
    · exact he
    exact B _ _ hv (extra_bay hv) he
  exact doubles_bound (fun w z hw hz=>(h₁ w hw).join (h₁ z hz)) (fun w z hw hz=>(h₂ w hw).join (h₂ z hz))
end Chambers.Skies.Median.Coast.Gust