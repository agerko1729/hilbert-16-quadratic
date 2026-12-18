import SingleCarry261
import SingleStreet261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {g v k A m r u : ℝ} {w : Flank.Well}
theorem pin_pair (v k A m r u : ℝ) :
    (model v k A m r u).ride 1 (-(model v k A m r u).β)=pair v k A m r u := by rw [Pair.ride,wall_eq];rfl

theorem street_side (hr : r∈Icc (-1/4:ℝ) (1/4)) (he : r≠0) (hh : -1/8<r) :
    ∃w:Flank.Well,w.Stream ∧ r*w.g<0 ∧ JoinedIn Pair.mixed w.boat stop := by
  obtain ⟨h,hE,hM⟩ := stroll hr
  have hs := h.sector he
  have hv : (0:ℝ)<1 := zero_lt_one
  have hq := hs.half hv hv
  have hd := (hs.full hv hv).good
  obtain ⟨w,c,N,s,hc,hg⟩ := Port.split hs hv hv (by linarith only [hh])
  have hu := hc
  rw [←wall_eq] at hu
  have hw := hc.strict (hu.inlet hd hq.2.1 hq.2.2) (h.dark hv hv hE)
  have hp := hu.carry hd (by rw [pin_pair];exact hM)
  rw [pin_pair] at hp
  exact ⟨w,hw,hg,hp.symm.trans (across hr (by norm_num))⟩

theorem stream (h : w.Stream) : JoinedIn Pair.mixed w.boat stop := by
  obtain ⟨v,hv,hg,hw⟩ := street_side (r:= -w.g/16) (by rcases (Flank.unit_iff _).mp h.unit with he|he <;> norm_num [he])
    (by rcases (Flank.unit_iff _).mp h.unit with he|he <;> norm_num [he])
    (by rcases (Flank.unit_iff _).mp h.unit with he|he <;> norm_num [he])
  have he : w.g=v.g := by
    rcases (Flank.unit_iff _).mp h.unit with he|he <;>
      rcases (Flank.unit_iff _).mp hv.unit with hh|hh <;> simp only [he,hh] at hg ⊢ <;> norm_num at hg
  exact (h.matches hv he).trans hw

theorem boundary (h : Sector A m r u) (hv : 0<v) (hk : 0<k) (he : A-1≤2*m*r)
    (hh : pair v k A m r u∈Pair.mixed) : JoinedIn Pair.mixed (pair v k A m r u) stop := by
  obtain ⟨hm,hr⟩ := h.negative he
  have ha (t:ℝ) (ht:0<t) : A-1<2*m*(r-t) := by linarith only [he,mul_neg_of_neg_of_pos hm ht]
  have hs (t:ℝ) (ht:0<t) : Sector A m (r-t) u :=
    automatic h.width h.scale h.roots hm (by linarith only [hr,ht]) (ha t ht).le
  have hp := path (fun _=>v) (fun _=>k) (fun _=>A) (fun _=>m) (fun t=>r-t) (fun _=>u)
    (fun _ _ => ⟨continuousAt_const,continuousAt_const,continuousAt_const,continuousAt_const,by fun_prop,continuousAt_const⟩)
    (fun t ht => by
      refine ⟨(zero_lt_one.trans h.width).ne',?_⟩
      rcases ht.1.eq_or_lt with rfl|ht
      · simpa only [sub_zero] using hh
      exact aligned_mem (hs _ ht) hv hk (ha _ ht))
  simp only [sub_zero] at hp
  exact hp.trans (reach (hs 1 zero_lt_one) hv hk (ha 1 zero_lt_one))
end Chambers.Twin.Branch.Mixed