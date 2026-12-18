import ExactOneBound261
open Set
noncomputable section
namespace Chambers
open Chambers.Affine
namespace OneOrbit.Plus
theorem completed : Equal := by
  rintro _ ⟨x,hx,hs,rfl⟩
  rcases Twin.Branch.exhaust hx hs with ⟨b,hb⟩|⟨a,e,ha,hj⟩
  · exact ⟨b,x,hb,rfl⟩
  obtain ⟨P,hP⟩:=Sct.Hold.start ha
  obtain ⟨Q,r,hr⟩:=Sct.Hold.land hP
  rcases hr.merit.eq_or_lt with ht|ht
  · exact (hr.level ht).reached hs hj
  exact (Sct.Hold.finish _ _ _ hr ht (hr.either.resolve_left ht.ne)).reached hs hj
theorem exact_seven : bins 1 equalCounts (1,1)=7:=seven opposite completed
end OneOrbit.Plus
theorem last_sum : minusCount equalCounts=bins (-1) equalCounts (1,1)+
    bins (-1) equalCounts (2,2)+bins (-1) equalCounts (3,3):=by
  rw [←count_minus]
  exact le_antisymm (OneOrbit.Plus.layers _) (bins_three (by norm_num) (by norm_num) (by norm_num))
private theorem rise3 {c : Cardinal.{0}} {n : ℕ} (h : ↑n < c) : (↑(n+1) : Cardinal) ≤ c := by
  rw [Nat.cast_add,Nat.cast_one,←Cardinal.succ_natCast]
  exact Order.succ_le_of_lt h
theorem exact_iff_last_rows:ExactCount ↔ bins (-1) equalCounts (1,1) ≤ 14 ∧
    bins (-1) equalCounts (2,2) ≤ 14 ∧ bins (-1) equalCounts (3,3) ≤ 6:=by
  rw [exact_iff_one,last_sum]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · by_contra! he
      have hh:=((add_le_add (add_le_add (rise3 (n:=14) he) Pairs.Three.bound) Pairs.six_triples).trans h)
      norm_num at hh
    · by_contra! he
      have hh:=((add_le_add (add_le_add OneOrbit.three (rise3 (n:=14) he)) Pairs.six_triples).trans h)
      norm_num at hh
    by_contra! he
    have hh:=((add_le_add (add_le_add OneOrbit.three Pairs.Three.bound) (rise3 (n:=6) he)).trans h)
    norm_num at hh
  rintro ⟨a,b,c⟩
  exact (add_le_add (add_le_add a b) c).trans (by norm_num)
end Chambers